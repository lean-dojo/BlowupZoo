#!/usr/bin/env python3
"""Independently validate proposed grid data and reproducible Lean source.

This is a low-memory Python input audit, not Lean verification. Binary64
decoding uses Python's IEEE-754 unpacker rather than the proposal generator's
dyadic decoder. The JSON report separates input validation from proof replay.
"""

import argparse
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
NAMES = ("A11", "A12", "A13", "A22", "A23", "A33")
SOURCE = ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation"
PRODUCTION = ROOT / "NavierStokes/Nonuniqueness/Profile/Certificates"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(script, *arguments):
    result = subprocess.run([sys.executable, "-B", str(HERE / script), *map(str, arguments)],
                            capture_output=True, text=True, check=False)
    if result.returncode:
        raise ValueError(result.stderr)


def compare(directory, prefix):
    paths = sorted(directory.glob(prefix))
    for path in paths:
        if path.read_bytes() != (PRODUCTION / path.name).read_bytes():
            raise ValueError(f"Nonreproducible generated source: {path.name}")
    return {p.name: digest(p) for p in paths}


def validate():
    report = {"status": "PythonInputValidationOnly", "leanVerification": "SeparateGuardLogs",
              "methodology": "IEEE-754 unpack plus exact integer ratios; bounded generator replay; "
              "byte comparison; authenticated source mutation rejection",
              "precision": 128, "entries": {}, "generatedModuleHashes": {}}
    provenance = json.loads((SOURCE / "provenance.json").read_text())
    for name in NAMES:
        raw = (SOURCE / f"{name}.hex").read_bytes()
        source_hash = hashlib.sha256(raw).hexdigest()
        if source_hash != provenance["arrays"][name]["hexSHA256"]:
            raise ValueError(f"Provenance mismatch: {name}")
        encoded = raw.decode().strip()
        if len(encoded) != 720000:
            raise ValueError(f"Wrong source shape: {name}")
        checked = 0
        covered = set()
        for block in range(10):
            payload = json.loads((SOURCE / "Grid" / f"{name}_{block}.json").read_text())
            if (payload["precision"] != 128 or payload["shape"] != [30, 150]
                    or payload["sourceSHA256"] != source_hash
                    or payload["sourceRowOffset"] != 30 * block
                    or len(payload["numerators"]) != 4500):
                raise ValueError(f"Invalid snapshot metadata: {name}_{block}")
            for j, proposed in enumerate(payload["numerators"]):
                index = 4500 * block + j
                numerator, denominator = struct.unpack(
                    ">d", bytes.fromhex(encoded[16 * index:16 * (index + 1)]))[0].as_integer_ratio()
                if numerator * 2 ** 128 != int(proposed) * denominator:
                    raise ValueError(f"Independent decoding mismatch: {name}:{index}")
                row, column = 30 * block + j // 150, j % 150
                if not (0 <= row < 300 and 0 <= column < 150):
                    raise ValueError(f"Out-of-range source index: {name}:{row},{column}")
                if (row, column) in covered:
                    raise ValueError(f"Duplicate source index: {name}:{row},{column}")
                covered.add((row, column))
                checked += 1
        if len(covered) != 45000:
            raise ValueError(f"Incomplete source cover: {name}")
        report["entries"][name] = {"sourceSHA256": source_hash, "shape": [300, 150],
                                   "tables": 10, "coefficientsIndependentlyMatched": checked,
                                   "indicesInRange": True, "coverageExact": True}
    with tempfile.TemporaryDirectory(prefix="hwy-grid-replay-") as temporary:
        temporary = Path(temporary)
        grid, generated = temporary / "grid", temporary / "lean"
        execute("generate-compensation-grid-shards.py", "--data", grid, "--output", generated)
        report["generatedModuleHashes"].update(compare(generated, "CompensationGrid*.lean"))
        for name in NAMES:
            for block in range(10):
                filename = f"{name}_{block}.json"
                if (grid / filename).read_bytes() != (SOURCE / "Grid" / filename).read_bytes():
                    raise ValueError(f"Nonreproducible snapshot: {filename}")
        rows = temporary / "rows"
        execute("generate-compensation-row-certificates.py", "--output", rows)
        report["generatedModuleHashes"].update(compare(rows, "*.lean"))
        angular = temporary / "angular"
        execute("generate-compensation-angular-certificates.py", "--output", angular)
        report["generatedModuleHashes"].update(compare(angular, "*.lean"))
        moments = temporary / "moments"
        execute("generate-compensation-moment-certificates.py",
                "--output", moments / "CompensationRadialMoments.lean")
        report["generatedModuleHashes"].update(compare(moments, "*.lean"))
        corrupted = temporary / "corrupted"
        corrupted.mkdir()
        shutil.copy2(SOURCE / "provenance.json", corrupted / "provenance.json")
        generator = runpy.run_path(str(HERE / "generate-compensation-grid-shards.py"))
        for name in NAMES:
            original = (SOURCE / f"{name}.hex").read_text()
            replacement = "1" if original[0] != "1" else "0"
            (corrupted / f"{name}.hex").write_text(replacement + original[1:])
            try:
                with redirect_stdout(io.StringIO()):
                    generator["generate"](corrupted, temporary / "bad-data",
                                          temporary / "bad-lean", [name])
            except ValueError as error:
                if "provenance" not in str(error):
                    raise
            else:
                raise ValueError(f"Mutated source was accepted: {name}")
            report["entries"][name]["sourceMutationRejected"] = True
        if (temporary / "bad-data").exists() or (temporary / "bad-lean").exists():
            raise ValueError("Rejected mutated source emitted candidate files")
    report["counts"] = {"sourceArrays": 6, "sourceWords": 270000, "gridSnapshots": 60,
                        "coefficientModules": 66, "rowSumModules": 66,
                        "angularRowModules": 67,
                        "radialMomentModules": 1,
                        "replayedModules": len(report["generatedModuleHashes"])}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "_out/hwy-grid-vector/generator-validation.json")
    args = parser.parse_args()
    report = validate()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Matched all 270000 coefficients, replayed {report['counts']['replayedModules']} "
          "Lean modules and 60 snapshots, rejected all six source mutations; "
          "Python audit only.")


if __name__ == "__main__":
    main()
