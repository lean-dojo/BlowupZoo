#!/usr/bin/env python3
"""Binary64 words of the ball eigenpairs, in the format of the eigenvector tables.

Reads eig-besselbasis.mat (solve.py) and writes, in the format of the ball kinds of
Compensation/extract-word-inputs.py: one file NAME.hex per array
(16 lowercase big-endian hex digits per binary64 word, row-major), grid.json (the numerator n
of every word on the grid 2^-96, as decimal strings) and provenance.json (shapes, word counts,
digests, the commit of this repository that holds the source file with these bytes, and the
scripts, inputs and quadrature that produced the data). Every word is decoded
as an exact dyadic rational and compared with the loaded value; the hex files are read back.

The stored words in Ball/Data/Eigenvectors are the words this script writes; their
provenance.json is the record of Compensation/extract-word-inputs.py (kind ball-eigenvectors),
and results/words-provenance.json is the provenance.json of a run of this script. The commit is
recorded only when the source file is committed.

Usage: words.py RESULTS_DIR DATA_DIR OUT_DIR
"""

import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.io import loadmat

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "lakefile.lean").is_file())
GRID_PRECISION = 96
MODES = {"even": 1257, "odd": 1260}
UPSTREAM = {"repository": "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness",
            "commit": "615ee6f3eca3abad7b5814fe9334bcd80bea0328"}
SCRIPTS = ("besselbasis.py", "assemble.py", "solve.py", "words.py")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def decode_word(word):
    exponent = (word >> 52) & 2047
    fraction = word & ((1 << 52) - 1)
    if exponent == 2047:
        raise ValueError("nonfinite word")
    if exponent == 0:
        magnitude = Fraction(fraction, 1 << 1074)
    elif exponent >= 1075:
        magnitude = Fraction(((1 << 52) + fraction) << (exponent - 1075))
    else:
        magnitude = Fraction((1 << 52) + fraction, 1 << (1075 - exponent))
    return -magnitude if (word >> 63) & 1 else magnitude


def grid_numerator(exact):
    scaled = exact * (1 << GRID_PRECISION)
    if scaled.denominator != 1:
        raise ValueError("a word is not a multiple of the grid unit")
    return scaled.numerator


def content_commit(path):
    """The last commit of this repository that changed `path`, if the file in that commit has the
    bytes of the working file; otherwise None (the current content is not committed)."""
    rel = str(Path(path).resolve().relative_to(ROOT)) if Path(path).resolve().is_relative_to(ROOT) else None
    if rel is None:
        return None
    try:
        commit = subprocess.run(["git", "-C", str(ROOT), "log", "--format=%H", "-n", "1", "--", rel],
                                capture_output=True, text=True, check=True).stdout.strip()
        blob = subprocess.run(["git", "-C", str(ROOT), "show", f"{commit}:{rel}"],
                              capture_output=True, check=True).stdout if commit else b""
    except (subprocess.CalledProcessError, FileNotFoundError):
        return None
    return commit if commit and hashlib.sha256(blob).hexdigest() == sha(path) else None


def main():
    res, data, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    mat = res / "eig-besselbasis.mat"
    solve = json.loads((res / "solve.json").read_text())
    if sha(mat) != solve["eig-besselbasis.mat"]["sha256"]:
        raise ValueError("eig-besselbasis.mat is not the file recorded in solve.json")
    values = loadmat(mat)
    SHAPES = {}
    for parity, n in MODES.items():
        m = values[f"eig_vec_{parity}"].shape[1]
        SHAPES.update({f"eig_val_{parity}": (m, 1), f"eig_vec_{parity}": (n, m)})
    out.mkdir(parents=True, exist_ok=True)
    provenance = {
        "repository": "this repository",
        "commit": content_commit(mat),
        "sourceSHA256": {"eig-besselbasis.mat": sha(mat)},
        "encoding": "16 lowercase big-endian hex digits per binary64 word, row-major",
        "source": (str(mat.resolve().relative_to(ROOT)) if mat.resolve().is_relative_to(ROOT)
                   else mat.name),
        "license": ("Computed in this repository from the pinned source files bessel_zeros.mat and "
                    "approx_Q.mat of the upstream repository, which are embedded with the project "
                    "owner's approval"),
        "extractor": {"path": str(Path(__file__).resolve().relative_to(ROOT)),
                      "sha256": sha(Path(__file__).resolve())},
        "kind": "ball-eigenvectors",
        "trust": "Literal inputs only; no eigenvalue, orthogonality or capture bound",
        "grid": {"file": "grid.json", "precision": GRID_PRECISION,
                 "entries": "decimal strings n with word value n / 2^precision"},
        "arrays": {},
        "computation": {
            "basis": ("besselBasis 32 (PDE.Fluid.Stokes.Ball) at the roots of bessel_zeros.mat, in the "
                      "order of the mode index of the eigenvector tables (even: meridional modes of even "
                      "degree, then azimuthal modes of odd degree; odd: e_z, meridional modes of odd "
                      "degree, then azimuthal modes of even degree)"),
            "problem": ("A V = B V Lambda with A = <b_k, Q b_l> and B the energy Gram "
                        "(1/4pi) int_B32 grad b_k : grad b_l + eta2 b_k . b_l, eta2 = 1/200 (Euclidean "
                        "volume divided by 4 pi); V^T B V = I; eigenvalues in decreasing order, each "
                        "the Rayleigh quotient of its stored column; each column has a positive entry "
                        "of largest modulus; entries on the grid 2^-96"),
            "inputs": {**UPSTREAM, "sha256": {"bessel_zeros.mat": sha(data / "bessel_zeros.mat"),
                                              "approx_Q.mat": sha(data / "approx_Q.mat")}},
            "scripts": {name: sha(HERE / name) for name in SCRIPTS},
            "quadrature": {"reference_rule": solve["reference_rule"],
                           "meaning": "Gauss-Legendre nodes in s = r/32 on [0, 1] x theta on [0, pi/2]",
                           "rules_compared": solve["rules"]},
            "next_eigenvalues": {p: solve[p]["K6_next_eigenvalue"] for p in ("even", "odd")},
        },
        "bounds": {},
    }
    grid = {"precision": GRID_PRECISION}
    for name, shape in SHAPES.items():
        v = np.asarray(values[name], dtype="<f8")
        if v.shape != shape or not np.isfinite(v).all():
            raise ValueError(f"unexpected {name}")
        words = v.reshape(-1).view("<u8")
        digest = hashlib.sha256()
        numerators = []
        for x, w in zip(v.reshape(-1), words):
            exact = decode_word(int(w))
            if exact != Fraction(float(x)):
                raise ValueError(f"decoder mismatch in {name}")
            digest.update(f"{exact.numerator}/{exact.denominator}\n".encode())
            numerators.append(str(grid_numerator(exact)))
        text = "".join(f"{int(w):016x}" for w in words)
        (out / f"{name}.hex").write_text(text)
        back = np.array([int(text[16 * i:16 * i + 16], 16) for i in range(v.size)], dtype="<u8")
        assert np.array_equal(back.view("<f8").reshape(shape), v)
        grid[name] = numerators
        provenance["arrays"][name] = {"shape": list(shape), "words": int(v.size),
                                     "hexSHA256": hashlib.sha256(text.encode()).hexdigest(),
                                     "rationalSHA256": digest.hexdigest()}
        provenance["bounds"][name] = {"max_abs_value": float(np.abs(v).max()),
                                      "min_value": float(v.min()),
                                      "max_numerator_bits": max(int(n).bit_length() for n in numerators)}
    grid_text = json.dumps(grid, separators=(",", ":")) + "\n"
    (out / "grid.json").write_text(grid_text)
    provenance["grid"]["sha256"] = hashlib.sha256(grid_text.encode()).hexdigest()
    (out / "provenance.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(f"wrote {sum(int(np.prod(s)) for s in SHAPES.values())} binary64 words to {out}")


if __name__ == "__main__":
    main()
