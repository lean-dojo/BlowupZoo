#!/usr/bin/env python3
"""The table P subtracted from the velocity residual of the 25 stored odd fields (route R2).

The split residual bound ||r_j|| <= ||a_j - P_j|| + ||q_j - P_j|| (r_j = a_j - q_j, a_j the field
operator of the stored field j, q_j = Q psibar_j on the ball and zero outside) holds for any P_j;
this script chooses P_j as the weighted L2 projection of q_j, on the odd quadrature of
finite-rank-fields.py (700 + 500 Gauss nodes in beta, the theta rule of 613 nodes), onto

  component 0: sin((2m+1) beta) cos((2l+1) theta),
  component 1: sin((2m+1) beta) sin((2l+1) theta),
  component 2: sin((2m+1) beta) sin((2l+2) theta),     m <= 300, l < 150,

and rounds the coefficients to 2^-28. Every component has the odd sines in beta, the parity of
the velocity residual tables (odd about beta = 0, even about beta = pi/2), so the split rule of
the residual pairing stays exact for the velocity part minus P. Row m of component c holds the coefficient of the field a
and the index l as entry 150 a + l; the rows are stored ten to a file
(Data/residual-p/c<c>-<k>.hex) as variable-length zigzag hexadecimal, the format of `hex_rows%`
(Numerics/Certificates/CompactRows.lean), one line per row.

--write writes the files; without it the script recomputes them and compares byte for byte (exit
1 on a difference). The script also prints delta of the PSD split
Gram(r) <= (1 + t) Gram(a - P) + (1 + 1/t) Gram(q - P) with the rounded P.
"""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"          # one thread: the projections round the same way on every run
import argparse, importlib.util, math, sys
from argparse import Namespace
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
COMP = HERE.parent
FR = COMP / "FiniteRank"
OUT = HERE / "Data" / "residual-p"
PREC, KB, L, ROWS = 28, 300, 150, 10


def zigzag_hex(x):
    z = 2 * x if x >= 0 else -2 * x - 1
    h = format(z, "x")
    return (format(len(h), "x") if len(h) < 16 else "0" + format(len(h), "03x")) + h


def load_frf():
    sys.path.insert(0, str(FR))
    spec = importlib.util.spec_from_file_location("frf", FR / "finite-rank-fields.py")
    frf = importlib.util.module_from_spec(spec)
    sys.modules["frf"] = frf
    spec.loader.exec_module(frf)
    return frf


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True, help="source data (UP.mat, eig.mat, approx_Q.mat, ...)")
    ap.add_argument("--profile", required=True,
                    help="the frozen candidate as a .mat file (finite-rank-fields.py --stage candidate)")
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    frf = load_frf()
    eig = str(COMP / "BallEigenpairs" / "results" / "eig-besselbasis.mat")
    frf.GROUPS["odd"]["bdry"] = 4
    frf.DATA_DIR = FR / "Data"
    frf.ball_input.use_frame("lean")
    _, frf.EIGEN["record"] = frf.ball_input.use_eigen(eig)
    ns = Namespace(data=a.data, profile=a.profile, N1=612, maxiter=60, rtol=1e-10, frame="lean",
                   eigen=eig)
    up, bm, lam = frf.odd_setup(ns)
    fields = frf.spectral_fields("odd")
    m = len(fields)
    ctx = frf.OddContext(ns, up, lam, bm, 700, 500, [], [])
    ctx.use_size(fields[0].M, fields[0].L)
    A = [np.empty_like(ctx.Fq[k][:m]) for k in range(3)]
    for j, phi in enumerate(fields):
        e = ctx.op.apply(phi)
        for k in range(3):
            A[k][j] = e[k]
    Q = [-ctx.Fq[k][:m] for k in range(3)]
    beta, th = np.asarray(ctx.beta.x), np.asarray(ctx.th.x)
    wb, wt = np.asarray(ctx.wb), np.asarray(ctx.wt)
    mm, ll = np.arange(KB + 1), np.arange(L)
    Bb = [np.sin(np.outer(beta, 2 * mm + 1))] * 3
    Bt = [np.cos(np.outer(th, 2 * ll + 1)), np.sin(np.outer(th, 2 * ll + 1)),
          np.sin(np.outer(th, 2 * ll + 2))]
    sb, st = np.sqrt(wb)[:, None], np.sqrt(wt)[:, None]
    coef = np.zeros((3, m, KB + 1, L), dtype=np.int64)
    AP = [np.empty_like(A[k]) for k in range(3)]
    QP = [np.empty_like(A[k]) for k in range(3)]
    for c in range(3):
        pb, pt = np.linalg.pinv(sb * Bb[c], rcond=1e-13), np.linalg.pinv(st * Bt[c], rcond=1e-13)
        for j in range(m):
            C = pb @ (sb * Q[c][j] * st.T) @ pt.T
            Ci = np.rint(C * 2.0 ** PREC).astype(np.int64)
            coef[c, j] = Ci
            P = Bb[c] @ (Ci / 2.0 ** PREC) @ Bt[c].T
            AP[c][j], QP[c][j] = A[c][j] - P, Q[c][j] - P
    D = np.diag(lam ** -0.5)
    Gq = ctx.gram(ctx.Fq, ctx.Fq)[:m, :m]
    H = D @ (frf.QUAD * Gq) @ D / 0.493
    w, U = np.linalg.eigh(H)
    half = U @ np.diag(np.sqrt(np.maximum(w, 0))) @ U.T
    def delta(G):
        G = D @ (frf.QUAD * G) @ D / 0.493
        return math.sqrt(max(np.linalg.eigvalsh(half @ G @ half).max(), 0.0))
    GA, GQ = ctx.gram(AP, AP), ctx.gram(QP, QP)
    infl = 25 * 3e-9 * np.diag(lam[:m]) / frf.QUAD
    ts = (0.1, 0.3, 1, 3, 10)
    print("delta PSD split %.3e, with 3e-9 on both Grams %.3e" % (
        min(delta((1 + t) * GA + (1 + 1 / t) * GQ) for t in ts),
        min(delta((1 + t) * (GA + infl) + (1 + 1 / t) * (GQ + infl)) for t in ts)))
    files = {}
    for c in range(3):
        for k in range((KB + ROWS) // ROWS):
            lines = []
            for row in range(k * ROWS, min(KB + 1, (k + 1) * ROWS)):
                lines.append("".join(zigzag_hex(int(coef[c, aa, row, l]))
                                     for aa in range(m) for l in range(L)))
            files[OUT / f"c{c}-{k:02d}.hex"] = "\n".join(lines) + "\n"
    bad = 0
    for p, text in files.items():
        if a.write:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        elif not p.exists() or p.read_text() != text:
            print("differs:", p)
            bad += 1
    print(("wrote" if a.write else "checked"), len(files), "files",
          "%.2f MB" % (sum(len(t) for t in files.values()) / 1e6), "" if a.write else f"{bad} differ")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
