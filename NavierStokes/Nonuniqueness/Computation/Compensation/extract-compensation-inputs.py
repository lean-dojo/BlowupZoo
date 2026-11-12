#!/usr/bin/env python3
"""Extract the pinned compensation arrays and bound proposals as exact words.

MATLAB v7.3 stores the dimensions in the opposite order from Julia's matrices.
Transpose each coefficient array before applying radial-row/angular-column
indexing. The proposed bound table remains input data, not proof evidence.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import runpy

import h5py
import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HERE = Path(__file__).resolve().parent
decode_word = runpy.run_path(str(HERE / "extract-word-inputs.py"))["decode_word"]


SOURCE_HASHES = {
    "approx_Q.mat": "882268ff1c2453c5bb24651683bef0cce164c790a03efb25430e87dba98a4502",
    "Q_bound.mat": "24a383f7d7e642ff38bd7fc5f946cdf3bd1b85d08ae7b9d3a6369797575886fc",
}
ENTRIES = ("A11", "A12", "A13", "A22", "A23", "A33")


def write_words(path, array):
    array = np.asarray(array, dtype="<f8")
    if not np.isfinite(array).all():
        raise ValueError(f"Nonfinite input in {path.name}")
    values = array.reshape(-1)
    words = values.view("<u8")
    digest = hashlib.sha256()
    for value, word in zip(values, words):
        exact = decode_word(int(word))
        if exact != Fraction(float(value)):
            raise ValueError("The dyadic decoder does not agree with the source value")
        digest.update(f"{exact.numerator}/{exact.denominator}\n".encode("ascii"))
    text = "".join(f"{int(word):016x}" for word in words)
    path.write_text(text)
    return {
        "shape": list(array.shape),
        "words": int(array.size),
        "firstWord": int(words[0]),
        "lastWord": int(words[-1]),
        "hexSHA256": hashlib.sha256(text.encode("ascii")).hexdigest(),
        "rationalSHA256": digest.hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "NavierStokes/Nonuniqueness/Profile/Data/Compensation")
    args = parser.parse_args()
    for filename, expected in SOURCE_HASHES.items():
        if hashlib.sha256((args.source / filename).read_bytes()).hexdigest() != expected:
            raise ValueError(f"{filename} is not the pinned source")
    args.output.mkdir(parents=True, exist_ok=True)
    record = {
        "repository": "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness",
        "commit": "615ee6f3eca3abad7b5814fe9334bcd80bea0328",
        "sourceSHA256": SOURCE_HASHES,
        "encoding": "16 lowercase hex digits per binary64 word, row-major after HDF5 transpose",
        "entryOrder": list(ENTRIES),
        "boundaryDescriptors": [["10", "11"], ["10", "00"], ["00", "01"],
                                ["10", "11"], ["00", "00"], ["00", "11"]],
        "physicalCutoffRadius": 32,
        "radialArgument": "pi * physical_radius / 64",
        "boundProposalRadialVariable": "unit_radius = physical_radius / 32",
        "boundProposalSpectralArgument": "pi * unit_radius / 2",
        "arrays": {},
        "trust": "Exact inputs only; the bound table has no certified analytic correspondence",
    }
    with h5py.File(args.source / "approx_Q.mat") as source:
        scale = source["scl_fac"][...]
        shape = source["shape"][...]
        if scale.tolist() != [1.0] or shape.tolist() != [4097, 2049]:
            raise ValueError("Unexpected source scale or evaluation-grid shape")
        record["storedScale"] = 1
        record["evaluationGridShape"] = [4097, 2049]
        for entry in ENTRIES:
            array = source[entry][...].T
            if array.shape != (300, 150):
                raise ValueError(f"Unexpected {entry} coefficient shape")
            record["arrays"][entry] = write_words(args.output / f"{entry}.hex", array)
    with h5py.File(args.source / "Q_bound.mat") as source:
        for endpoint in ("lo", "hi"):
            array = source[f"Q_WkInf_{endpoint}"][...].T
            if array.shape != (13, 6):
                raise ValueError("Unexpected derivative-bound proposal shape")
            record["arrays"][f"bounds_{endpoint}"] = write_words(
                args.output / f"bounds_{endpoint}.hex", array)
    (args.output / "provenance.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
