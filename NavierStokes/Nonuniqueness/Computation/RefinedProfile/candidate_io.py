"""Reading, padding and writing stationary candidates in the layout of boundary set 2.

A candidate is the array set (u1, u2, u3, p) of the source file UP.mat: u1 and u3 have M radial
rows and L angular columns, u2 has M + 1 rows and is the polar overwrite of u1, p has M rows.
Candidates computed here are stored as npz files with the keys u1, u2, u3, p and scale, and are
exported as binary64 words in the encoding of Profile/Data (16 lowercase big-endian hex digits
per word, row-major), together with the sha256 of the hex text and of the exact rationals
(ASCII numerator/denominator plus newline, row-major).
"""

import hashlib
import json
import os
import struct
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

SPECTRAL = Path(__file__).resolve().parent.parent / "Spectral"
sys.path.insert(0, str(SPECTRAL))

from spectral_basis import SpectralField, load_field, polar_from_radial  # noqa: E402

PROFILE_SET = 2
ARRAYS = ("u1", "u2", "u3", "p")


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_candidate(path):
    """A set-2 candidate from a source .mat file, an npz file written by save_candidate, or a
    folder of hex words written by export_words (checked against its provenance.json)."""
    if Path(path).is_dir():
        return load_words(path)
    path = str(path)
    if path.endswith(".npz"):
        with np.load(path) as z:
            return SpectralField(z["u1"], z["u2"], z["u3"], z["p"], PROFILE_SET,
                                 float(z["scale"]))
    return load_field(path, PROFILE_SET)


def padded(field, M, L):
    """The same candidate with M radial and L angular modes (new coefficients are zero)."""
    def pad(A, m, l):
        out = np.zeros((m, l))
        out[:A.shape[0], :A.shape[1]] = A[:m, :l]
        return out
    u1 = pad(field.u1, M, L)
    return SpectralField(u1, polar_from_radial(u1, PROFILE_SET), pad(field.u3, M, L),
                         pad(field.p, M, L), PROFILE_SET, field.scale)


def with_step(field, d1, d3, dp):
    """field + (d1, d3, dp) with the polar overwrite of the new radial array."""
    u1 = field.u1 + d1
    return SpectralField(u1, polar_from_radial(u1, PROFILE_SET), field.u3 + d3, field.p + dp,
                         PROFILE_SET, field.scale)


def atomic_savez(path, **arrays):
    path = Path(path)
    tmp = path.with_name(path.name + ".tmp.npz")
    np.savez(tmp, **arrays)
    os.replace(tmp, path)


def save_candidate(path, field):
    atomic_savez(path, u1=field.u1, u2=field.u2, u3=field.u3, p=field.p,
                 scale=np.array(field.scale))


def hex_words(A):
    words = np.asarray(A, dtype=np.float64).ravel()
    return "".join(struct.pack(">d", float(x)).hex() for x in words)


def rational_digest(A):
    h = hashlib.sha256()
    for x in np.asarray(A, dtype=np.float64).ravel():
        q = Fraction(float(x))
        h.update(f"{q.numerator}/{q.denominator}\n".encode("ascii"))
    return h.hexdigest()


def export_words(field, out_dir, provenance):
    """Write u1.hex, u2.hex, u3.hex, p.hex and provenance.json into out_dir."""
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    arrays = {}
    for name in ARRAYS:
        A = getattr(field, name)
        text = hex_words(A)
        (out_dir / f"{name}.hex").write_text(text)
        arrays[name] = {"shape": list(A.shape), "words": int(A.size),
                        "hexSHA256": hashlib.sha256(text.encode("ascii")).hexdigest(),
                        "rationalSHA256": rational_digest(A)}
    rec = dict(provenance)
    rec["encoding"] = "16 lowercase big-endian hex digits per binary64 word, row-major"
    rec["scale"] = field.scale
    rec["arrays"] = arrays
    (out_dir / "provenance.json").write_text(json.dumps(rec, indent=2) + "\n")
    return rec


def read_words(path, shape):
    text = Path(path).read_text().strip()
    return np.frombuffer(bytes.fromhex(text), dtype=">f8").astype(np.float64).reshape(shape)


def load_words(folder):
    """The candidate stored as hex words in folder, after checking every hexSHA256."""
    folder = Path(folder)
    prov = json.loads((folder / "provenance.json").read_text())
    arr = {}
    for name in ARRAYS:
        rec = prov["arrays"][name]
        text = (folder / f"{name}.hex").read_text()
        if hashlib.sha256(text.encode("ascii")).hexdigest() != rec["hexSHA256"]:
            raise ValueError(f"{name}.hex does not match provenance.json")
        arr[name] = read_words(folder / f"{name}.hex", tuple(rec["shape"]))
    return SpectralField(arr["u1"], arr["u2"], arr["u3"], arr["p"], PROFILE_SET,
                         float(prov["scale"]))
