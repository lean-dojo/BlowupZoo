#!/usr/bin/env python3
"""Generalized eigenpairs of (A, B) on the ball basis besselBasis 32 (float64, untrusted).

Inputs are the matrices of assemble.py for several quadrature rules (the last one is the
reference). For each sector the script

* measures the convergence of the scaled matrix S = B^(-1/2) A B^(-1/2), of the leading
  eigenvalues and of the captured span against the reference rule;
* solves S u = lambda u at the reference rule and keeps the m largest eigenpairs (m = 19 even,
  25 odd) in decreasing order, with v_j = B^(-1/2) u_j (so V^T B V = I) and the sign fixed by a
  positive entry of largest modulus; K6 is the next eigenvalue lambda_(m+1);
* rounds every entry of V to the grid 2^-96 of the eigenvector tables (a change of at most
  2^-97) and stores lambda_j as the Rayleigh quotient of the stored v_j, computed in
  double-double arithmetic;
* checks V^T B V = I and V^T A V = Lambda in double-double arithmetic on the stored words.

The output eig-besselbasis.mat has the four arrays of eig.mat (eig_val_even 19 x 1,
eig_vec_even 1257 x 19, eig_val_odd 25 x 1, eig_vec_odd 1260 x 25), with the coordinates
referring to besselBasis 32 at the stored roots in the order of the mode index; its MAT-file
header text is fixed, so the bytes are reproducible.

Usage: solve.py SCRATCH_DIR OUT_DIR RULE [RULE ...] [--counts M_EVEN M_ODD]
(RULE = N_SxN_THETA, reference last; --counts changes the numbers of kept eigenpairs; the
default 19 25 keeps 19 even pairs, and in the odd sector the 25 pairs above 0.46)
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np
import scipy.io

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Spectral"))
from ddarith import DD, dd_matmul, exact_matmul, two_prod  # noqa: E402

M_CAPTURED = {"even": 19, "odd": 25}
GRID_BITS = 96
HEADER = b"MATLAB 5.0 MAT-file, ball eigenpairs on besselBasis 32 (Hou-Wang-Yang data)"


def snap(V):
    return np.ldexp(np.round(np.ldexp(V, GRID_BITS)), -GRID_BITS)


def dd_value(x):
    return x.hi + x.lo


def grams_dd(A, B, V):
    """V^T B V and V^T A V in double-double (B diagonal)."""
    p, e = two_prod(B[:, None], V)
    GB = dd_matmul(V.T, DD(p, e))
    GA = dd_matmul(V.T, exact_matmul(A, V))
    return GB, GA


def principal_sines(V1, V2, B):
    """Sines of the principal angles between span V1 and span V2 in the B inner product."""
    def orth(V):
        q, _ = np.linalg.qr(np.sqrt(B)[:, None] * V)
        return q
    Q1, Q2 = orth(V1), orth(V2)
    return np.linalg.svd(Q1 - Q2 @ (Q2.T @ Q1), compute_uv=False)


def solve_sector(z, m):
    A, B = z["A"], z["B"]
    Bh = 1.0 / np.sqrt(B)
    S = Bh[:, None] * A * Bh[None, :]
    w, U = np.linalg.eigh((S + S.T) / 2)
    w, U = w[::-1], U[:, ::-1]
    V = Bh[:, None] * U[:, :m]
    for j in range(m):
        k = np.argmax(np.abs(V[:, j]))
        if V[k, j] < 0:
            V[:, j] = -V[:, j]
    return w, V, S


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("scratch", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("rules", nargs="+")
    ap.add_argument("--counts", type=int, nargs=2, default=[M_CAPTURED["even"], M_CAPTURED["odd"]])
    a = ap.parse_args()
    scratch, out, rules = a.scratch, a.out, a.rules
    counts = dict(zip(("even", "odd"), a.counts))
    out.mkdir(parents=True, exist_ok=True)
    arrays, summary = {}, {"rules": rules, "reference_rule": rules[-1], "grid_bits": GRID_BITS}
    for parity in ("even", "odd"):
        m = counts[parity]
        zs = {r: np.load(scratch / f"A_{parity}_{r}.npz") for r in rules}
        ref = zs[rules[-1]]
        w_ref, V_ref, S_ref = solve_sector(ref, m)
        conv = []
        for r in rules[:-1]:
            w, V, S = solve_sector(zs[r], m)
            conv.append({"rule": r,
                         "max_abs_S_minus_reference_over_max_abs_S":
                             float(np.abs(S - S_ref).max() / np.abs(S_ref).max()),
                         "max_abs_eigenvalue_change_top_m_plus_1":
                             float(np.max(np.abs(w[:m + 1] - w_ref[:m + 1]))),
                         "max_relative_eigenvalue_change_top_m_plus_1":
                             float(np.max(np.abs(w[:m + 1] / w_ref[:m + 1] - 1))),
                         "largest_principal_sine_captured_span":
                             float(principal_sines(V, V_ref, ref["B"]).max()),
                         "max_abs_B_change_relative":
                             float(np.max(np.abs(zs[r]["B"] / ref["B"] - 1)))})
        A, B = ref["A"], ref["B"]
        V = snap(V_ref)
        GB, GA = grams_dd(A, B, V)
        lam = dd_value(GA).diagonal() / dd_value(GB).diagonal()
        GBv, GAv = dd_value(GB), dd_value(GA)
        I = np.eye(m)
        rel = GAv / np.sqrt(np.outer(lam, lam))
        checks = {
            "max_abs_VtBV_minus_I": float(np.abs(GBv - I).max()),
            "max_abs_VtAV_minus_Lambda": float(np.abs(GAv - np.diag(lam)).max()),
            "max_abs_Lambda^-1/2_VtAV_Lambda^-1/2_minus_I": float(np.abs(rel - I).max()),
            "max_abs_stored_lambda_minus_float_eigenvalue": float(np.max(np.abs(lam - w_ref[:m]))),
            "max_snap_change": float(np.abs(V - V_ref).max()),
        }
        arrays[f"eig_val_{parity}"] = lam.reshape(m, 1)
        arrays[f"eig_vec_{parity}"] = V
        summary[parity] = {
            "N": int(A.shape[0]), "m": m,
            "eigenvalues": lam.tolist(),
            "K6_next_eigenvalue": float(w_ref[m]),
            "spectrum_top_40": w_ref[:40].tolist(),
            "lambda_min_pencil": float(w_ref[-1]),
            "max_abs_V_entry": float(np.abs(V).max()),
            "min_nonzero_abs_V_entry": float(np.abs(V[V != 0]).min()),
            "max_grid_numerator_bits": int(np.ceil(np.log2(np.abs(np.ldexp(V, GRID_BITS)).max()))),
            "checks_double_double": checks,
            "convergence_against_reference": conv,
        }
        print(parity, json.dumps({k: v for k, v in summary[parity].items()
                                  if k not in ("spectrum_top_40",)}, indent=1), flush=True)
    mat = out / "eig-besselbasis.mat"
    scipy.io.savemat(mat, arrays, format="5", do_compression=False, oned_as="column")
    raw = bytearray(mat.read_bytes())
    raw[:116] = HEADER.ljust(116, b" ")
    mat.write_bytes(bytes(raw))
    back = scipy.io.loadmat(mat)
    for k, v in arrays.items():
        assert back[k].shape == v.shape and np.array_equal(back[k], v), k
    summary["eig-besselbasis.mat"] = {"sha256": hashlib.sha256(bytes(raw)).hexdigest(),
                                    "bytes": len(raw),
                                    "arrays": {k: list(v.shape) for k, v in arrays.items()}}
    (out / "solve.json").write_text(json.dumps(summary, indent=1) + "\n")
    print(json.dumps(summary["eig-besselbasis.mat"]))


if __name__ == "__main__":
    main()
