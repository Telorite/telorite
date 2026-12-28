#!/usr/bin/env python3
"""Project official Unicode 18 mark categories/NFKC into a test-only oracle."""
import argparse
import hashlib
import re
from pathlib import Path

SOURCES = {
    "DerivedGeneralCategory.txt": "d6b151d2d40ee9b1876d26f417980f45ffae47b6055ccf7203cb31f07a030f94",
    "DerivedCoreProperties.txt": "09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9",
    "NormalizationTest.txt": "25a50d816764b04abfb4a646d3eb2b2a803284c3873d9a06757b94fe4513dde3",
}


def source(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"{path.name}: wrong Unicode 18 source digest")
    return data.decode("utf-8").splitlines()


def ranges(lines):
    for line in lines:
        match = re.match(r"([0-9A-F]+)(?:\.\.([0-9A-F]+))?\s*;\s*(\w+)\b", line)
        if match:
            first, last, kind = match.groups()
            yield int(first, 16), int(last or first, 16), kind


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("category", type=Path)
    parser.add_argument("properties", type=Path)
    parser.add_argument("normalization", type=Path)
    parser.add_argument("--unassigned", action="store_true")
    args = parser.parse_args()
    gc = list(ranges(source(args.category, SOURCES["DerivedGeneralCategory.txt"])))
    if args.unassigned:
        print("# Unicode 18.0.0 General_Category Cn ranges, inclusive")
        for first, last, kind in gc:
            if kind == "Cn":
                print(f"{first:X}\t{last:X}")
        return
    properties = list(ranges(source(args.properties, SOURCES["DerivedCoreProperties.txt"])))
    marks = {
        n: kind
        for first, last, kind in gc
        if kind in {"Mn", "Mc", "Me"}
        for n in range(first, last + 1)
    }
    alpha = {
        n
        for first, last, kind in properties
        if kind == "Alphabetic"
        for n in range(first, last + 1)
    }
    lower = {
        n
        for first, last, kind in properties
        if kind == "Changes_When_Lowercased"
        for n in range(first, last + 1)
    }

    # UAX #15 NormalizationTest columns c1..c5: NFKC(c1) == c4.
    # Part 1 covers all code points with nontrivial normalization.
    singleton = {}
    for line in source(args.normalization, SOURCES["NormalizationTest.txt"]):
        columns = line.split("#", 1)[0].split(";")
        if len(columns) < 5:
            continue
        c1, _, c3, c4, _ = [tuple(int(x, 16) for x in c.split()) for c in columns[:5]]
        if len(c1) != 1:
            continue
        singleton[c1[0]] = c4
        # The base q never composes with the fixture marks.
        assert not (len(c3) > 1 and c3[0] == 0x71), (c1, c3)

    assert len(marks) == 2580
    assert len(alpha & marks.keys()) == 1390
    assert not (lower & marks.keys())
    print("# Unicode 18.0.0: scalar, general category, Alphabetic, NFKC scalar sequence")
    for n, category in sorted(marks.items()):
        nfkc = singleton.get(n, (n,))
        assert nfkc and all(x in marks for x in nfkc), (n, nfkc)
        print(f"{n:04X}\t{category}\t{int(n in alpha)}\t" + " ".join(f"{x:04X}" for x in nfkc))


if __name__ == "__main__":
    main()
