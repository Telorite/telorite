#!/usr/bin/env python3
"""Clean-room structural schema adapter: local official Bot API HTML only."""
import argparse
from hashlib import sha256
from html.parser import HTMLParser
import itertools
import json
from pathlib import Path
import re

IDENT = re.compile(r"[A-Za-z][A-Za-z0-9_]*\Z")
FIELD = re.compile(r"[a-z][a-z0-9_]*\Z")
PRIMITIVES = {"String": "string", "Integer": "integer", "Boolean": "boolean",
              "Float": "number", "Float number": "number",
              "True": "literal_true", "False": "literal_false"}

def norm(text):
    return " ".join(text.split())

class Tables(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.owner = ""
        self.heading = None
        self.table = None
        self.depth = 0
        self.row = None
        self.cell = None
        self.tables = []
    def handle_starttag(self, tag, attrs):
        if tag in {"h1", "h2", "h3", "h4", "h5", "h6"} and not self.depth:
            self.owner = ""
            self.heading = (tag, [])
        elif tag == "table":
            self.depth += 1
            if self.depth == 1:
                self.table = []
        elif self.depth == 1:
            if tag == "tr":
                self.row = []
            elif tag in {"th", "td"} and self.row is not None:
                self.cell = []
            elif tag == "br" and self.cell is not None:
                self.cell.append(" ")
    def handle_data(self, data):
        if self.heading is not None:
            self.heading[1].append(data)
        if self.depth and self.cell is not None:
            self.cell.append(data)
    def handle_endtag(self, tag):
        if self.heading and tag == self.heading[0]:
            h, parts = self.heading
            name = norm("".join(parts))
            if h == "h4" and IDENT.fullmatch(name):
                self.owner = name
            self.heading = None
        elif self.depth == 1 and tag in {"td", "th"} and self.cell is not None:
            self.row.append(norm("".join(self.cell)))
            self.cell = None
        elif self.depth == 1 and tag == "tr" and self.row is not None:
            self.table.append(self.row)
            self.row = None
        elif tag == "table" and self.depth:
            self.depth -= 1
            if not self.depth:
                self.tables.append((self.owner, self.table))
                self.table = None

def type_ast(raw):
    raw = norm(raw)
    if raw in PRIMITIVES:
        return {"kind": PRIMITIVES[raw]}
    # Array of A or B is ambiguous (array of union vs union of array and B).
    if " or " in raw and not raw.startswith("Array of "):
        options = [type_ast(x) for x in raw.split(" or ")]
        if all(x["kind"] != "unknown" for x in options):
            return {"kind": "union", "options": options}
    if raw.startswith("Array of ") and " or " not in raw:
        inner = type_ast(raw[len("Array of "):])
        if inner["kind"] != "unknown":
            return {"kind": "array", "item": inner}
    if IDENT.fullmatch(raw) and raw[0].isupper():
        return {"kind": "reference", "name": raw}
    return {"kind": "unknown"}

def extract(raw):
    parser = Tables()
    parser.feed(raw.decode("utf-8", errors="strict"))
    parser.close()
    sections = {}
    diagnostics = []
    for owner, rows in parser.tables:
        if not rows:
            continue
        header = [x.lower() for x in rows[0]]
        if header == ["field", "type", "description"]:
            kind = "object"
        elif header == ["parameter", "type", "required", "description"]:
            kind = "method"
        else:
            diagnostics.append({"owner": owner, "reason": "unrecognized_table_header",
                                "columns": len(header)})
            continue
        if not owner:
            diagnostics.append({"owner": owner, "reason": "no_named_h4"})
            continue
        key = (kind, owner)
        if key in sections:
            raise ValueError(f"duplicate schema table: {kind} {owner}")
        fields = {}
        for i, row in enumerate(rows[1:], 1):
            if len(row) != len(header) or not FIELD.fullmatch(row[0]):
                diagnostics.append({"owner": owner, "row": i, "reason": "unrecognized_row"})
                continue
            field, raw_type, *tail = row
            description = tail[-1]
            if field in fields:
                raise ValueError(f"duplicate field: {owner}.{field}")
            if kind == "object":
                presence = "optional" if re.match(r"^Optional[.:](?:\s|$)", description) else "required"
                if not description or re.match(r"^Optional\b", description) and presence == "required":
                    presence = "unknown"
            else:
                presence = {"yes": "required", "optional": "optional", "no": "optional",
                            "required": "required"}.get(tail[0].lower(), "unknown")
            ty = type_ast(raw_type)
            if ty["kind"] == "unknown":
                diagnostics.append({"owner": owner, "field": field, "reason": "unparsed_type"})
            if presence == "unknown":
                diagnostics.append({"owner": owner, "field": field, "reason": "unparsed_presence"})
            fields[field] = {
                "field": field, "presence": presence, "type": ty,
                "documented_type": raw_type,
                "presence_condition": "not_extracted",
                "semantic_constraints": "not_extracted",
                "table_row": i,
            }
        sections[key] = {"kind": kind, "name": owner, "fields": list(fields.values()),
                         "scope": "field_table_only"}
    if not sections:
        raise ValueError("no recognized schema tables: input is not usable Bot API HTML")
    return {"source": {"url": "https://core.telegram.org/bots/api",
                       "sha256": sha256(raw).hexdigest(),
                       "provenance": "caller-supplied local HTML (not authenticated by parser)"},
            "completeness": "not_claimed",
            "sections": list(sections.values()), "diagnostics": diagnostics}

def witness(ty):
    k = ty["kind"]
    if k == "string": return "sample"
    if k == "integer": return 1
    if k == "boolean": return True
    if k == "number": return 1.5
    if k == "literal_true": return True
    if k == "literal_false": return False
    if k == "array": return []
    if k == "union":
        for option in ty["options"]:
            value = witness(option)
            if value is not None: return value
    return None

def cases(contract, max_pairs=64):
    result = []
    for section in contract["sections"]:
        required = [x for x in section["fields"] if x["presence"] == "required"]
        optional = [x for x in section["fields"] if x["presence"] == "optional"]
        # These are field-table presence patterns, not validated API messages.
        req = [x["field"] for x in required]
        opt = [x["field"] for x in optional]
        patterns = [("required_only", req)]
        patterns += [("optional_single", req + [name]) for name in opt]
        patterns += [("optional_pair", req + list(pair))
                     for pair in itertools.islice(itertools.combinations(opt, 2), max_pairs)]
        if len(opt) > 2:
            patterns.append(("all_known", req + opt))
        for label, present in patterns:
            record = {"section": section["name"], "kind": section["kind"],
                      "case": label, "present": present,
                      "expectation": "satisfies_known_required_presence_only",
                      "api_validity": "unverified"}
            vals = {x["field"]: witness(x["type"]) for x in section["fields"]
                    if x["field"] in present}
            if all(v is not None for v in vals.values()):
                record["scalar_or_empty_array_witness"] = vals
            result.append(record)
        for missing in req:
            result.append({"section": section["name"], "kind": section["kind"],
                           "case": "missing_required", "present": [x for x in req if x != missing],
                           "missing": missing, "expectation": "violates_documented_required_presence",
                           "api_validity": "unverified"})
    return result

def lean_string(s):
    # Identifiers validated; type strings are Unicode text. JSON escaping generally
    # works, but use explicitly escaped Lean literals (avoid JSON unicode escapes).
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t") + '"'

def lean_type(ty):
    k = ty["kind"]
    if k == "reference": return f"(.reference {lean_string(ty['name'])})"
    if k == "array": return f"(.array {lean_type(ty['item'])})"
    if k == "union": return "(.union [" + ", ".join(lean_type(x) for x in ty["options"]) + "])"
    return "." + {"string":"str", "integer":"integer", "number":"number", "boolean":"bool",
                  "literal_true":"trueOnly", "literal_false":"falseOnly", "unknown":"unknown"}[k]

def lean(contract, model):
    lines = [model.rstrip(), "", "namespace DocContract", ""]
    for i, section in enumerate(contract["sections"]):
        name = f"schema{i}"
        lines.append(f"-- {section['kind']} {section['name']}")
        lines.append(f"def {name} : List Field := [")
        fields = []
        for field in section["fields"]:
            fields.append("  { name := " + lean_string(field["field"]) + ", presence := ." +
                          field["presence"] + ", ty := " + lean_type(field["type"]) + " }")
        lines.append(",\n".join(fields))
        lines.append("]")
        for j, field in enumerate(section["fields"]):
            if field["presence"] != "required":
                continue
            q = lean_string(field["field"])
            lines.append(f"example (actual : List String) (h : RequiredPresent {name} actual) : {q} ∈ actual := by")
            lines.append(f"  apply h {{ name := {q}, presence := .required, ty := {lean_type(field['type'])} }}")
            lines.append(f"  · simp [{name}]")
            lines.append("  · rfl")
        lines.append("")
    lines.append("end DocContract")
    return "\n".join(lines) + "\n"

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("html", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--max-pairs", type=int, default=64)
    p.add_argument("--fixture", action="store_true", help="label handcrafted input as nonofficial")
    args = p.parse_args()
    if args.max_pairs < 0:
        p.error("--max-pairs must be nonnegative")
    contract = extract(args.html.read_bytes())
    if args.fixture:
        contract["source"]["url"] = None
        contract["source"]["provenance"] = "handcrafted nonofficial fixture"
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "requirements.json").write_text(json.dumps(contract, ensure_ascii=False, indent=2)+"\n")
    (args.output / "presence_cases.json").write_text(json.dumps(cases(contract, args.max_pairs), ensure_ascii=False, indent=2)+"\n")
    model = Path(__file__).with_name("PresenceModel.lean").read_text()
    (args.output / "Generated.lean").write_text(lean(contract, model))

if __name__ == "__main__":
    main()
