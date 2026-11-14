"""Coefficient arrays of the finite-rank fields as integer numerators on dyadic grids.

A stored field consists of the radial array u1, the swirl array u3 and the pressure array p,
each of shape M x L (radial index m, angular index l) and each on its own dyadic grid: the
coefficient (m, l) of array A is n / 2^P_A with an integer numerator n. The polar array u2 is
not stored; it is the polar overwrite of u1 (`Spectral/spectral_basis.polar_from_radial`), an
exact rational map of the stored numerators that the reconstruction recomputes.

One JSON file per field, written without spaces:
  {"boundarySet": B, "shape": [M, L], "precision": {"u1": P1, "u3": P3, "p": Pp},
   "u1": [n_00, n_01, ..., n_0(L-1), n_10, ...], "u3": [...], "p": [...]}
with JSON integers in row-major order. The digest of an array is the SHA-256 of its numerators
as decimal lines ("n\\n" per entry, row-major), independent of the JSON formatting.
"""

import hashlib
import json
from pathlib import Path

import numpy as np

STORED = ("u1", "u3", "p")


def numerators(a, precision):
    """Nearest integers to a * 2^precision (ties to even), as int64."""
    n = np.rint(np.asarray(a, dtype=np.float64) * float(2 ** precision))
    if np.max(np.abs(n), initial=0) >= 2 ** 53:
        raise ValueError("numerator beyond 2^53")
    return n.astype(np.int64)


def values(n, precision):
    """Exact binary64 values n / 2^precision (|n| < 2^53)."""
    return np.asarray(n, dtype=np.float64) / float(2 ** precision)


def snap(a, precision):
    return values(numerators(a, precision), precision)


def numerator_digest(n):
    return hashlib.sha256("".join(f"{int(x)}\n" for x in np.ravel(n)).encode()).hexdigest()


def encode(arrays, precision, boundary_set):
    """JSON text of one field and the integer numerator arrays."""
    shape = list(arrays["u1"].shape)
    nums = {}
    for k in STORED:
        if list(arrays[k].shape) != shape:
            raise ValueError(f"{k} has shape {arrays[k].shape}, not {shape}")
        nums[k] = numerators(arrays[k], precision[k])
    body = {"boundarySet": boundary_set, "shape": shape,
            "precision": {k: int(precision[k]) for k in STORED}}
    body.update({k: [int(x) for x in nums[k].ravel()] for k in STORED})
    return json.dumps(body, separators=(",", ":")) + "\n", nums


def write_field(path, arrays, precision, boundary_set):
    """Write one field file; returns its record (digests, sizes, numerator bits)."""
    text, nums = encode(arrays, precision, boundary_set)
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    rec = {"file": path.name, "sha256": hashlib.sha256(text.encode()).hexdigest(),
           "bytes": len(text.encode()), "shape": list(arrays["u1"].shape), "arrays": {}}
    for k in STORED:
        n = nums[k]
        rec["arrays"][k] = {"precision": int(precision[k]),
                            "numeratorSHA256": numerator_digest(n),
                            "maxNumeratorBits": int(max(int(abs(x)).bit_length()
                                                        for x in n.ravel())),
                            "zeroEntries": int(np.sum(n == 0))}
    return rec


def read_field(path, record=None):
    """Arrays u1, u3, p (exact binary64 values) of a field file, after checking the file and
    numerator digests of `record` when given."""
    path = Path(path)
    text = path.read_text()
    if record is not None and hashlib.sha256(text.encode()).hexdigest() != record["sha256"]:
        raise ValueError(f"{path} does not match its digest")
    body = json.loads(text)
    M, L = body["shape"]
    out = {}
    for k in STORED:
        n = np.array(body[k], dtype=np.int64).reshape(M, L)
        if record is not None and numerator_digest(n) != record["arrays"][k]["numeratorSHA256"]:
            raise ValueError(f"{path}: {k} does not match its numerator digest")
        out[k] = values(n, body["precision"][k])
    return out, body
