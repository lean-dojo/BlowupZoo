"""Lean data modules of the stored finite-rank fields, and the check of their provenance.

The fields are the files Data/Even/jNN.json (19 fields, boundary set 3) and Data/Odd/jNN.json
(25 fields, boundary set 4) written by finite-rank-fields.py (format in field_words.py). Lean
reads the JSON files where they are: each data module imports the numerators of a few fields
with `packed_int_rows%` (rows of 150 signed slots, 32 bits even and 40 bits odd) and the grid
exponents with `json_data%`, both through `include_str`, and checks the numerator bounds in the
kernel. No second copy of the data is written.

  python3 -I field-data-modules.py --write   writes the data modules
  python3 -I field-data-modules.py --check   recomputes every digest, precision, numerator bit
                                             count and zero count of Data/provenance.json from
                                             the field files, checks the pinned digest of
                                             provenance.json, the slot widths and bounds the Lean
                                             modules use, and that the committed data modules
                                             are the ones --write produces
"""

import argparse
import hashlib
import json
import textwrap
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "Data"
LEAN = HERE.parent.parent / "Profile" / "FiniteRank"
PROVENANCE_SHA256 = "035c2f95eff0ecf4450c253ef31e2df07760902c754f6cbe57d166b926a08800"
# SHA-256 of the concatenated hexadecimal file digests of each family, in index order.
FAMILY_SHA256 = {
    "even": "f8a9be39ae68ed17e33081a97a9535518d2f75681b8107ae4a7319731aa33371",
    "odd": "cece8ee282c17ca8b3d6f41bf39bb932837139e5ac748820caa191474b8c56a9",
}
SHAPE = [300, 150]
STORED = ("u1", "u3", "p")
LEAN_FIELD = {"u1": "radial", "u3": "swirl", "p": "pressure"}
SHARD = 5
# family: (directory, Lean name, count, boundary set, slot width, guard widths u1 u3 p)
FAMILIES = {
    "even": ("Even", "Even", 19, 3, 32, (31, 29, 29)),
    "odd": ("Odd", "Odd", 25, 4, 40, (39, 35, 35)),
}

HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import CAS.Numerics.PackedJson
"""


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def numerator_digest(values):
    return sha256("".join(f"{int(x)}\n" for x in values).encode())


def shards(count):
    return [list(range(k, min(k + SHARD, count))) for k in range(0, count, SHARD)]


def module_name(family, k):
    return f"Stored{FAMILIES[family][1]}Data{k}"


def module_text(family, k, indices):
    directory, name, _, bset, width, guards = FAMILIES[family]
    lower = name.lower()
    first, last = indices[0], indices[-1]
    bound = {a: guards[i] - 1 for i, a in enumerate(STORED)}
    summary = (f"The numerators of the {lower} finite-rank fields `j = {first}, …, {last}` "
               f"(boundary set {bset}), read from "
               f"`Computation/FiniteRank/Data/{directory}/j{first:02d}.json` to "
               f"`j{last:02d}.json` as rows of `150` signed slots of `{width}` bits, with the "
               "exponents of the dyadic grids recorded in each file. The SHA-256 digests of the "
               "files and of their numerators are in `Data/provenance.json`, which "
               "`field-data-modules.py --check` recomputes from the files. For each field the "
               f"kernel checks that every radial numerator is at most `2 ^ {bound['u1']}` and "
               f"every swirl and pressure numerator at most `2 ^ {bound['u3']}` in absolute "
               "value. The module is written by `Computation/FiniteRank/field-data-modules.py`.")
    lines = [HEADER, "/-!", f"# Stored {lower} finite-rank fields `{first}` to `{last}`", "",
             textwrap.fill(summary, width=100, break_long_words=False, break_on_hyphens=False),
             "-/", "", "@[expose] public section", "",
             "namespace NavierStokes.Nonuniqueness.FiniteRank", ""]
    for j in indices:
        path = f'"../../Computation/FiniteRank/Data/{directory}/j{j:02d}.json"'
        decl = f"stored{name}Tables{j:02d}"
        lines += [f"/-- The stored {lower} field `{j}`, from `Data/{directory}/j{j:02d}.json`. -/",
                  f"def {decl} : StoredTables {width} 300 150 where"]
        for a in STORED:
            lines += [f"  {LEAN_FIELD[a]}Precision :=",
                      f'    json_data% (include_str {path}) "precision.{a}"']
        for a in STORED:
            lines += [f"  {LEAN_FIELD[a]} := packed_int_rows% {width} 150",
                      f'    (include_str {path}) "{a}"']
        lines += ["",
                  f"/-- Every radial numerator of the stored {lower} field `{j}` is at most "
                  f"`2 ^ {bound['u1']}` and every swirl",
                  f"and pressure numerator at most `2 ^ {bound['u3']}` in absolute value. -/",
                  f"theorem {decl}_rowBoundCheck (m : Fin 300) :",
                  f"    {decl}.rowBoundCheck {guards[0]} {guards[1]} {guards[2]} m = true := by",
                  "  revert m", "  decide +kernel", ""]
    lines += ["end NavierStokes.Nonuniqueness.FiniteRank", ""]
    text = "\n".join(lines)
    for i, line in enumerate(text.splitlines()):
        if len(line) > 100:
            raise ValueError(f"line {i + 1} of {module_name(family, k)} exceeds 100 characters")
    return text


def all_modules():
    out = {}
    for family, (_, _, count, _, _, _) in FAMILIES.items():
        for k, indices in enumerate(shards(count)):
            out[LEAN / f"{module_name(family, k)}.lean"] = module_text(family, k, indices)
    return out


def check():
    failures, notes = [], []

    def expect(condition, message):
        if not condition:
            failures.append(message)

    prov_bytes = (DATA / "provenance.json").read_bytes()
    expect(sha256(prov_bytes) == PROVENANCE_SHA256, "provenance.json differs from its pinned digest")
    prov = json.loads(prov_bytes)
    for family, (directory, _, count, bset, width, guards) in FAMILIES.items():
        record = prov["families"][family]
        expect(record["count"] == count and record["boundarySet"] == bset
               and record["shape"] == SHAPE and record["directory"] == directory,
               f"{family}: count, boundary set, shape or directory")
        files = sorted((DATA / directory).glob("j*.json"))
        expect([f.name for f in files] == [f"j{j:02d}.json" for j in range(count)],
               f"{family}: field files")
        expect(sorted(record["fields"]) == [f"j{j:02d}" for j in range(count)],
               f"{family}: field records")
        total, digests, maxbits = 0, [], {a: 0 for a in STORED}
        for j in range(count):
            key, path = f"j{j:02d}", DATA / directory / f"j{j:02d}.json"
            rec, data = record["fields"][key], path.read_bytes()
            total += len(data)
            digests.append(sha256(data))
            expect(rec["file"] == path.name and rec["sha256"] == sha256(data)
                   and rec["bytes"] == len(data), f"{family} {key}: file digest or size")
            body = json.loads(data)
            expect(body["boundarySet"] == bset and body["shape"] == SHAPE
                   and rec["shape"] == SHAPE, f"{family} {key}: boundary set or shape")
            for a in STORED:
                values, arec = body[a], rec["arrays"][a]
                expect(len(values) == SHAPE[0] * SHAPE[1]
                       and all(isinstance(x, int) for x in values), f"{family} {key} {a}: entries")
                bits = max(abs(x).bit_length() for x in values)
                maxbits[a] = max(maxbits[a], bits)
                expect(body["precision"][a] == arec["precision"],
                       f"{family} {key} {a}: precision")
                expect(numerator_digest(values) == arec["numeratorSHA256"],
                       f"{family} {key} {a}: numerator digest")
                expect(bits == arec["maxNumeratorBits"], f"{family} {key} {a}: numerator bits")
                expect(sum(1 for x in values if x == 0) == arec["zeroEntries"],
                       f"{family} {key} {a}: zero entries")
        expect(total == record["bytes"], f"{family}: total size")
        expect(sha256("".join(digests).encode()) == FAMILY_SHA256[family],
               f"{family}: digest of the file digests")
        for i, a in enumerate(STORED):
            expect(maxbits[a] < guards[i] < width,
                   f"{family} {a}: {maxbits[a]} bits do not fit the guard of {guards[i]} bits")
        print(f"{family}: {count} fields, {total} bytes, numerator bits "
              + ", ".join(f"{a} {maxbits[a]}" for a in STORED)
              + f"; digest of the file digests {sha256(''.join(digests).encode())}")
    for script, digest in prov["scripts"].items():
        path = HERE.parent / script if script.startswith("Spectral/") else HERE / script
        if not path.is_file() or sha256(path.read_bytes()) != digest:
            notes.append(f"note: {script} changed after provenance.json was written")
    for path, text in all_modules().items():
        expect(path.is_file() and path.read_text() == text, f"{path.name} is not the generated text")
    for note in notes:
        print(note)
    for failure in failures:
        print("FAIL:", failure)
    print("check passed" if not failures else f"check failed ({len(failures)} failures)")
    return not failures


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.write:
        for path, text in all_modules().items():
            path.write_text(text)
            print("wrote", path.relative_to(HERE.parent.parent))
        return 0
    return 0 if check() else 1


if __name__ == "__main__":
    sys.exit(main())
