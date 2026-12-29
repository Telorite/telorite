import copy
import json
from pathlib import Path
import tempfile
import unittest
import extract

ROOT = Path(__file__).parent
RAW = (ROOT / "fixture.html").read_bytes()

class AdapterTests(unittest.TestCase):
    def setUp(self):
        self.contract = extract.extract(RAW)
        self.obj, self.method = self.contract["sections"]
    def test_exact_sections(self):
        self.assertEqual([(x["kind"], x["name"]) for x in self.contract["sections"]],
                         [("object", "SampleObject"), ("method", "sampleMethod")])
    def test_fields(self):
        self.assertEqual([(x["field"], x["presence"]) for x in self.obj["fields"]],
                         [("id", "required"), ("owner", "required"), ("name", "optional"),
                          ("enabled", "optional"), ("items", "optional"), ("unclear", "unknown")])
        self.assertEqual([x["presence"] for x in self.method["fields"]],
                         ["required", "optional", "unknown"])
    def test_types(self):
        self.assertEqual(self.obj["fields"][1]["type"], {"kind":"reference", "name":"User"})
        self.assertEqual(self.obj["fields"][3]["type"], {"kind":"literal_true"})
        self.assertEqual(self.obj["fields"][4]["type"],
                         {"kind":"array", "item":{"kind":"array", "item":{"kind":"reference", "name":"Thing"}}})
        self.assertEqual(self.obj["fields"][5]["type"], {"kind":"unknown"})
        self.assertEqual(self.method["fields"][0]["type"],
                         {"kind":"union", "options":[{"kind":"integer"},{"kind":"string"}]})
    def test_review_boundaries(self):
        self.assertEqual(self.contract["completeness"], "not_claimed")
        self.assertEqual(len(self.contract["diagnostics"]), 4)
        for sec in self.contract["sections"]:
            for f in sec["fields"]:
                self.assertEqual(f["presence_condition"], "not_extracted")
                self.assertEqual(f["semantic_constraints"], "not_extracted")
    def test_presence_positive_and_negative(self):
        cases = extract.cases(self.contract)
        self.assertEqual(len(cases), 13)
        by_sec = {s["name"]:s for s in self.contract["sections"]}
        for case in cases:
            req = {f["field"] for f in by_sec[case["section"]]["fields"] if f["presence"]=="required"}
            present = set(case["present"])
            self.assertEqual(case["api_validity"], "unverified")
            if case["case"] == "missing_required":
                self.assertEqual(req - present, {case["missing"]})
            else:
                self.assertTrue(req <= present)
        self.assertTrue(all("scalar_or_empty_array_witness" not in x
                            for x in cases if x["section"]=="SampleObject"))
    def test_pair_limit(self):
        limited = extract.cases(self.contract, 1)
        self.assertEqual(sum(x["case"]=="optional_pair" for x in limited), 1)
        self.assertEqual(sum(x["case"]=="optional_single" for x in limited), 4)
    def test_scalar_literals(self):
        self.assertEqual(extract.witness({"kind":"literal_false"}), False)
        self.assertEqual(extract.witness({"kind":"array", "item":{"kind":"unknown"}}), [])
        self.assertIsNone(extract.witness({"kind":"reference","name":"User"}))
    def test_duplicate_field_rejected(self):
        mutated = RAW.replace(b"<td>owner</td>", b"<td>id</td>")
        with self.assertRaisesRegex(ValueError, "duplicate field"):
            extract.extract(mutated)
    def test_duplicate_schema_rejected(self):
        a = b'<h4>Obj</h4><table><tr><td>Field</td><td>Type</td><td>Description</td></tr><tr><td>id</td><td>Integer</td><td>ID</td></tr></table>'
        with self.assertRaisesRegex(ValueError, "duplicate schema"):
            extract.extract(a+a)
    def test_invalid_input_rejected(self):
        with self.assertRaisesRegex(ValueError, "no recognized"):
            extract.extract(b"<html>not schema</html>")
    def test_lean_generation(self):
        model = (ROOT / "PresenceModel.lean").read_text()
        lean = extract.lean(self.contract, model)
        self.assertIn('ty := (.reference "User")', lean)
        self.assertIn('presence := .unknown', lean)
        self.assertEqual(lean.count("example (actual"), 3)
        self.assertIn("RequiredPresent schema0 actual", lean)
    def test_determinism(self):
        self.assertEqual(extract.extract(RAW), self.contract)
        self.assertEqual(extract.cases(self.contract), extract.cases(copy.deepcopy(self.contract)))

if __name__ == "__main__":
    unittest.main()
