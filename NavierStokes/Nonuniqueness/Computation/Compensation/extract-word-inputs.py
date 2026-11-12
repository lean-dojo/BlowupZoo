#!/usr/bin/env python3
"""Import pinned binary64 words of the Hou-Wang-Yang data as exact-data artifacts.

The kinds are the stationary profile (UP.mat), the approximate eigenpair (up_eig.mat), the
Bessel-type root tables (bessel_zeros.mat) and the ball eigenvectors on the divergence-free basis
(eig-besselbasis.mat, written by Computation/BallEigenpairs/solve.py).
The output is proposed literal input, not a residual or stability certificate. The pure Lean decoder
interprets each bit word as an exact dyadic rational. For the ball kinds the script also writes
grid.json, the numerators of every word on the grid with GRID_PRECISION fractional bits; Lean
checks each numerator against its word before using it.

The Lean build checks the stored files against each other, not against the source. For the ball
kinds, --check recomputes every digest recorded in provenance.json from the stored files (word
files, decoded rationals, grid numerators); with --source it also regenerates all files from the
pinned source and compares the word files and grid.json byte for byte and provenance.json field
by field, except the record of the extractor.

The provenance records of the ball kinds (Ball/Data/BesselZeros and Ball/Data/Eigenvectors)
name this extractor at its old LeanPDE path, PDE/Fluid/NavierStokes/HouWangYang/Computation/
Compensation, with the digest it had when it wrote them, so --check notes that the extractor
changed. The source of the ball eigenvectors is a file of this repository, recorded without a
commit; --check also compares the tracked file with its pinned SHA-256.

From the repository root, with the MAT files of the pinned source outside the tree and
C=NavierStokes/Nonuniqueness/Computation:

    python3 -B $C/Compensation/extract-word-inputs.py --source UP.mat
    python3 -B $C/Compensation/extract-word-inputs.py --kind eigenpair --source up_eig.mat
    python3 -B $C/Compensation/extract-word-inputs.py --kind bessel-zeros --source bessel_zeros.mat
    python3 -B $C/Compensation/extract-word-inputs.py --kind ball-eigenvectors \\
        --source $C/BallEigenpairs/results/eig-besselbasis.mat

and the same ball kinds with --check (and optionally --source) to verify the tracked files.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess

import numpy as np
from scipy.io import loadmat

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())


SOURCE_SHA256 = "c654a7f3ae86446e705d16ac925087c23fa6ca38931b9034770023b5de50bba3"
EIGEN_SOURCE_SHA256 = "8b72114a0856615a15b206d0122072ed441b626df8ac1f781802dd08470e0843"
SHAPES = {"u1": (300, 150), "u2": (301, 150), "u3": (300, 150), "p": (300, 150)}
REPOSITORY = "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness"
LICENSE_STATUS = ("The source repository has no license file at this commit; the data are "
                  "embedded with the project owner's approval and this provenance record.")
COMMIT = "615ee6f3eca3abad7b5814fe9334bcd80bea0328"
GRID_PRECISION = 96
UPSTREAM_ORIGIN = {"repository": REPOSITORY, "commit": COMMIT, "license": LICENSE_STATUS}
# eig-besselbasis.mat is a file of this repository (Computation/BallEigenpairs/solve.py).
EIGENPAIRS_PATH = "NavierStokes/Nonuniqueness/Computation/BallEigenpairs/results/eig-besselbasis.mat"
BALL_KINDS = {
    "bessel-zeros": {
        **UPSTREAM_ORIGIN,
        "file": "bessel_zeros.mat",
        "sha256": "731f0c56ece56e736d5e16dd00c8503755cc22a1e86d47bb9ca59f038fb84a54",
        "output": "Ball/Data/BesselZeros",
        "shapes": {"Y_zeros": (96, 32), "Z_zeros": (95, 31)},
        "trust": "Literal inputs only; no root, interlacing or completeness claim",
    },
    "ball-eigenvectors": {
        "repository": "this repository",
        "commit": None,
        "path": EIGENPAIRS_PATH,
        "license": ("Computed in this repository from the pinned source files bessel_zeros.mat "
                    "and approx_Q.mat of the upstream repository, which are embedded with the "
                    "project owner's approval"),
        "file": "eig-besselbasis.mat",
        "sha256": "057b877b26730a442eca7ac27d87112efae5a832ca2e3f57ad61e6e1c5d6f2b7",
        "output": "Ball/Data/Eigenvectors",
        "shapes": {"eig_val_even": (19, 1), "eig_vec_even": (1257, 19),
                   "eig_val_odd": (25, 1), "eig_vec_odd": (1260, 25)},
        "trust": "Literal inputs only; no eigenvalue, orthogonality or capture bound",
        "computation": {
            "basis": ("besselBasis 32 (PDE.Fluid.Stokes.Ball) at the roots of bessel_zeros.mat, "
                      "in the order of the mode index of the eigenvector tables"),
            "problem": ("A V = B V Lambda with A = <b_k, Q b_l> and B the energy Gram of the "
                        "basis on B(0, 32), eta2 = 1/200; V^T B V = I; eigenvalues in "
                        "decreasing order; entries on the grid 2^-96"),
            "scripts": "NavierStokes/Nonuniqueness/Computation/BallEigenpairs",
        },
    },
}


def decode_word(word):
    exponent = (word >> 52) & 2047
    fraction = word & ((1 << 52) - 1)
    if exponent == 2047:
        raise ValueError("A nonfinite word cannot be an exact profile coefficient")
    if exponent == 0:
        magnitude = Fraction(fraction, 1 << 1074)
    elif exponent >= 1075:
        magnitude = Fraction(((1 << 52) + fraction) << (exponent - 1075))
    else:
        magnitude = Fraction((1 << 52) + fraction, 1 << (1075 - exponent))
    return -magnitude if (word >> 63) & 1 else magnitude


def grid_numerator(exact):
    """The integer n with exact = n / 2^GRID_PRECISION; every ball word is on this grid."""
    scaled = exact * (1 << GRID_PRECISION)
    if scaled.denominator != 1:
        raise ValueError("A word is not a multiple of the grid unit")
    return scaled.numerator


def float64_values(data, name, shape):
    """The stored binary64 array, which must have the expected shape and finite entries."""
    values = data[name]
    if values.dtype != np.float64:
        raise ValueError(f"{name} is stored as {values.dtype}, not as binary64")
    if values.shape != shape or not np.isfinite(values).all():
        raise ValueError(f"Unexpected {name} matrix")
    return values


def extractor_record():
    """The path of this script and the SHA-256 of its bytes."""
    script = Path(__file__).resolve()
    return {"path": str(script.relative_to(ROOT)),
            "sha256": hashlib.sha256(script.read_bytes()).hexdigest()}


def rational_digest(words):
    """The digest of the decoded rationals, one "numerator/denominator" line per word."""
    digest = hashlib.sha256()
    for word in words:
        exact = decode_word(word)
        digest.update(f"{exact.numerator}/{exact.denominator}\n".encode())
    return digest.hexdigest()


def hex_words(text):
    """The words of a file of 16 hexadecimal digits per word."""
    if len(text) % 16:
        raise ValueError("A word file must hold 16 hexadecimal digits per word")
    return [int(text[16 * k:16 * k + 16], 16) for k in range(len(text) // 16)]


def source_record(spec):
    """The location of the source file: its upstream URL, or its path in this repository."""
    if spec["repository"] == "this repository":
        return spec["path"]
    return f"{spec['repository']}/blob/{spec['commit']}/data/{spec['file']}"


def check_source_commit(spec):
    """For a source file of this repository, the file at the recorded commit, or the tracked file
    when no commit is recorded, must have the pinned SHA-256. Raises on a mismatch; returns False if
    git, the commit or the file is unavailable."""
    if spec["commit"] is None:
        path = ROOT / spec["path"]
        if not path.is_file():
            return False
        if hashlib.sha256(path.read_bytes()).hexdigest() != spec["sha256"]:
            raise ValueError(f"{spec['path']} is not the pinned {spec['file']}")
        return True
    for repository in (ROOT / ".lake/packages/LeanPDE", ROOT):
        try:
            blob = subprocess.run(["git", "-C", str(repository), "show",
                                   f"{spec['commit']}:{spec['path']}"],
                                  capture_output=True, check=True).stdout
        except (subprocess.CalledProcessError, FileNotFoundError):
            continue
        if hashlib.sha256(blob).hexdigest() != spec["sha256"]:
            raise ValueError(f"The commit {spec['commit']} holds another {spec['file']}")
        return True
    return False


def ball_outputs(kind, source):
    """The texts of the hex word files, grid.json and provenance.json of a ball kind."""
    spec = BALL_KINDS[kind]
    if hashlib.sha256(source.read_bytes()).hexdigest() != spec["sha256"]:
        raise ValueError(f"The source is not the pinned {spec['file']}")
    data = loadmat(source)
    provenance = {"repository": spec["repository"], "commit": spec["commit"],
                  "sourceSHA256": {spec["file"]: spec["sha256"]},
                  "encoding": "16 lowercase big-endian hex digits per binary64 word, row-major",
                  "source": source_record(spec),
                  "license": spec["license"], "extractor": extractor_record(),
                  "kind": kind, "trust": spec["trust"],
                  "grid": {"file": "grid.json", "precision": GRID_PRECISION,
                           "entries": "decimal strings n with word value n / 2^precision"},
                  "arrays": {}}
    if "computation" in spec:
        provenance["computation"] = spec["computation"]
    grid = {"precision": GRID_PRECISION}
    files = {}
    for name, shape in spec["shapes"].items():
        values = float64_values(data, name, shape)
        words = [int(word) for word in values.reshape(-1).view("<u8")]
        numerators = []
        for value, word in zip(values.reshape(-1), words):
            exact = decode_word(word)
            if exact != Fraction(float(value)):
                raise ValueError(f"Dyadic decoder mismatch in {name}")
            numerators.append(str(grid_numerator(exact)))
        text = "".join(f"{word:016x}" for word in words)
        files[f"{name}.hex"] = text
        grid[name] = numerators
        provenance["arrays"][name] = {"shape": list(shape), "words": int(values.size),
                                     "hexSHA256": hashlib.sha256(text.encode()).hexdigest(),
                                     "rationalSHA256": rational_digest(words)}
    files["grid.json"] = json.dumps(grid, separators=(",", ":")) + "\n"
    provenance["grid"]["sha256"] = hashlib.sha256(files["grid.json"].encode()).hexdigest()
    files["provenance.json"] = json.dumps(provenance, indent=2) + "\n"
    return files


def ball_output_dir(kind, output):
    return output or ROOT / "NavierStokes/Nonuniqueness" / BALL_KINDS[kind]["output"]


def import_ball(kind, source, output):
    """Write the hex words, grid numerators and provenance of a ball kind."""
    output = ball_output_dir(kind, output)
    output.mkdir(parents=True, exist_ok=True)
    files = ball_outputs(kind, source)
    for name, text in files.items():
        (output / name).write_text(text)
    words = sum(np.prod(s) for s in BALL_KINDS[kind]["shapes"].values())
    print(f"Imported {words} exact binary64 words")


def check_ball(kind, source, output):
    """Recompute the digests of provenance.json from the stored files; with a source, also
    compare every stored file with its regeneration. Raises on the first mismatch."""
    spec = BALL_KINDS[kind]
    output = ball_output_dir(kind, output)
    provenance = json.loads((output / "provenance.json").read_text())
    expected = {"repository": spec["repository"], "commit": spec["commit"],
                "sourceSHA256": {spec["file"]: spec["sha256"]}}
    for key, value in expected.items():
        if provenance.get(key) != value:
            raise ValueError(f"provenance.json records another {key}")
    grid_text = (output / "grid.json").read_text()
    if hashlib.sha256(grid_text.encode()).hexdigest() != provenance["grid"]["sha256"]:
        raise ValueError("grid.json does not match its recorded digest")
    grid = json.loads(grid_text)
    if grid["precision"] != GRID_PRECISION or provenance["grid"]["precision"] != GRID_PRECISION:
        raise ValueError("Unexpected grid precision")
    for name, shape in spec["shapes"].items():
        record = provenance["arrays"][name]
        text = (output / f"{name}.hex").read_text()
        words = hex_words(text)
        if record["shape"] != list(shape) or record["words"] != len(words):
            raise ValueError(f"{name}.hex does not have the recorded shape")
        if hashlib.sha256(text.encode()).hexdigest() != record["hexSHA256"]:
            raise ValueError(f"{name}.hex does not match its recorded digest")
        if rational_digest(words) != record["rationalSHA256"]:
            raise ValueError(f"The words of {name}.hex do not decode to the recorded rationals")
        numerators = grid[name]
        if len(numerators) != len(words) or any(
                int(n) != grid_numerator(decode_word(w)) for n, w in zip(numerators, words)):
            raise ValueError(f"The grid numerators of {name} are not those of its words")
    if source is not None:
        for name, text in ball_outputs(kind, source).items():
            if name == "provenance.json":
                fresh, stored = json.loads(text), dict(provenance)
                fresh.pop("extractor")
                stored.pop("extractor", None)
                same = fresh == stored
            else:
                same = (output / name).read_text() == text
            if not same:
                raise ValueError(f"{name} differs from its regeneration from the source")
    if provenance.get("extractor") != extractor_record():
        print("Note: the extractor changed after these files were written")
    if spec["repository"] == "this repository" and not check_source_commit(spec):
        print(f"Note: the source file at {spec['commit'] or spec['path']} is not available; "
              "it was not compared")
    words = sum(np.prod(s) for s in spec["shapes"].values())
    print(f"Checked {words} words of {spec['file']}"
          + (" against the source" if source is not None else ""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--kind", choices=["profile", "eigenpair", *BALL_KINDS],
                        default="profile")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", action="store_true",
                        help="check the stored files of a ball kind against provenance.json")
    args = parser.parse_args()
    if args.check:
        if args.kind not in BALL_KINDS:
            parser.error("--check applies to the ball kinds")
        check_ball(args.kind, args.source, args.output)
        return
    if args.source is None:
        parser.error("--source is required")
    if args.kind in BALL_KINDS:
        import_ball(args.kind, args.source, args.output)
        return
    is_eigenpair = args.kind == "eigenpair"
    source_hash = EIGEN_SOURCE_SHA256 if is_eigenpair else SOURCE_SHA256
    source_name = "up_eig.mat" if is_eigenpair else "UP.mat"
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != source_hash:
        raise ValueError(f"The source is not the pinned {source_name}")
    data = loadmat(args.source)
    if data["scl_fac"].shape != (1, 1) or float(data["scl_fac"][0, 0]) != 22:
        raise ValueError("Unexpected physical compactification scale")
    if args.output is None:
        args.output = ROOT / "NavierStokes/Nonuniqueness/Profile/Data"
        if is_eigenpair:
            args.output /= "Eigenpair"
    shapes = dict(SHAPES)
    if is_eigenpair:
        shapes["lambda"] = (1, 1)
    args.output.mkdir(parents=True, exist_ok=True)
    provenance = {"sourceSHA256": source_hash,
                  "encoding": "16 lowercase big-endian hex digits per binary64 word, row-major",
                  "source": "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/"
                            f"blob/615ee6f3eca3abad7b5814fe9334bcd80bea0328/data/{source_name}",
                  "kind": args.kind, "scale": 22,
                  "trust": "Literal inputs only; no residual, stability or eigenpair proof",
                  "arrays": {}}
    for name, shape in shapes.items():
        values = float64_values(data, name, shape)
        words = values.reshape(-1).view("<u8")
        rational_digest = hashlib.sha256()
        for value, raw_word in zip(values.reshape(-1), words):
            exact = decode_word(int(raw_word))
            if exact != Fraction(float(value)):
                raise ValueError(f"Dyadic decoder mismatch in {name}")
            rational_digest.update(f"{exact.numerator}/{exact.denominator}\n".encode())
        text = "".join(f"{int(word):016x}" for word in words)
        (args.output / f"{name}.hex").write_text(text)
        provenance["arrays"][name] = {"shape": list(shape), "words": int(values.size),
                                     "hexSHA256": hashlib.sha256(text.encode()).hexdigest(),
                                     "rationalSHA256": rational_digest.hexdigest()}
    (args.output / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(f"Imported {sum(np.prod(s) for s in shapes.values())} exact binary64 words")


if __name__ == "__main__":
    main()
