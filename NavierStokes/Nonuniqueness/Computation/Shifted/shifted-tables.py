#!/usr/bin/env python3
"""The shifted tables Q_a = s P_a - mu W(B_a) of the residual kernel (untrusted, float64 rounding,
checked exactly in Lean): P the stored table of the mu = 0 route (residual-p/*.hex at 2^-28), s the
field scale, W(B_a) the odd-sine coefficients `weightedCoeffTrunc` of the weighted velocity of the
stored shifted field B_a. Writes rows at 2^-37 in the compact hex format of residual-p-fit.py."""
import argparse, json, sys
from fractions import Fraction as Fr
from math import comb
from pathlib import Path
import numpy as np
REPO = Path(__file__).resolve().parent.parent
F, M, L, KB = 25, 300, 150, 300

def zigzag_hex(x):
    z = 2 * x if x >= 0 else -2 * x - 1
    h = format(z, "x")
    return (format(len(h), "x") if len(h) < 16 else "0" + format(len(h), "03x")) + h

def read_hex_row(line):
    out, i = [], 0
    while i < len(line):
        d = int(line[i], 16)
        if d == 0:
            n = int(line[i + 1:i + 4], 16); i += 4
        else:
            n = d; i += 1
        z = int(line[i:i + n], 16); i += n
        out.append(z // 2 if z % 2 == 0 else -(z + 1) // 2)
    return out

def load_P():
    """P[c][m][150 a + l] integers at 2^-28."""
    P = []
    for c in range(3):
        rows = []
        for b in range(31):
            p = REPO / "Determinant/Data/residual-p" / f"c{c}-{b:02d}.hex"
            if not p.exists(): break
            for line in p.read_text().split("\n"):
                if line.strip(): rows.append(read_hex_row(line.strip()))
        assert len(rows) == 301, len(rows)
        P.append(rows)
    return P

def cb(n): return comb(2 * n, n)
def conv(l, j):   # angularConversion = oddCosineInt / 4^(2l+1)
    return Fr(2 * cb(l + j + 1) * cb(l - j), 4 ** (2 * l + 1)) if j <= l else Fr(0)

def tan_cos(k, i):
    return 1 if i == k else (2 * (-1) ** (k - i) if i < k else 0)

def weighted(u1, u3):
    """weightedCoeffTrunc as float64 arrays W[k] of shape (301, 150) for the exact arrays u1, u3
    (Fractions, shape 300 x 150)."""
    convf = np.zeros((L, L))
    for l in range(L):
        for j in range(l + 1):
            convf[l, j] = float(conv(l, j))
    # cosine coefficients of the columns
    T = np.zeros((M + 2, M + 2))           # T[k, i] = tan_cos(k, i)
    for k in range(M + 2):
        for i in range(k + 1):
            T[k, i] = tan_cos(k, i)
    W = np.zeros((3, M + 2, L))
    WRB = np.zeros((M + 2, L)); WPB = np.zeros((M + 2, L)); WSB = np.zeros((M + 2, L))
    for l in range(L):
        c = [u1[m][l] for m in range(M)]
        d = [c[k] - (c[k - 1] if (l != 0 and k > 0) else 0) if k < M else (-(c[M - 1]) if l != 0 else 0)
             for k in range(M + 1)]
        WRB[:, l] = np.array([float(x) for x in d]) @ T[:M + 1, :]
        mu = (2 * l + 1) * (2 * l + 2)
        s0 = Fr(3, 2) if l == 0 else Fr(2)
        p = [Fr(0)] * (M + 1)
        for k in range(M):
            p[k] += s0 * c[k]
            p[k + 1] += (Fr(k + 1, 2) if l == 0 else Fr(k + 2, 2)) * c[k]
            if k > 0:
                p[k - 1] -= Fr(k, 2) * c[k]
        p = [-x / mu for x in p]
        dp = [p[k] - (p[k - 1] if (l != 0 and k > 0) else 0) if k < M + 1 else (-(p[M]) if l != 0 else 0)
              for k in range(M + 2)]
        WPB[:, l] = np.array([float(x) for x in dp]) @ T[:M + 2, :]
        e = [u3[m][l] for m in range(M)]
        ds = [e[k] - (e[k - 1] if k > 0 else 0) if k < M else -e[M - 1] for k in range(M + 1)]
        WSB[:, l] = np.array([float(x) for x in ds]) @ T[:M + 1, :]
    W[0] = WRB @ convf
    W[1] = (WPB @ convf) * (2 * np.arange(L) + 1)[None, :]
    W[2] = WSB
    assert np.all(W[:, M + 1, :] == 0) or np.max(np.abs(W[:, M + 1, :])) < 1e-12
    return W[:, :M + 1, :]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fields", required=True); ap.add_argument("--out", required=True)
    ap.add_argument("--mu", required=True, help="the shift as a fraction p/q")
    ap.add_argument("--scale-bits", type=int, default=2)
    a = ap.parse_args()
    mu = float(Fr(a.mu))
    P = load_P()
    Q = [[[0] * (F * L) for _ in range(301)] for _ in range(3)]
    worst = 0.0
    for f in range(F):
        body = json.loads((Path(a.fields) / f"j{f:02d}.json").read_text())
        pr = body["precision"]
        u1 = [[Fr(body["u1"][m * L + l], 2 ** pr["u1"]) for l in range(L)] for m in range(M)]
        u3 = [[Fr(body["u3"][m * L + l], 2 ** pr["u3"]) for l in range(L)] for m in range(M)]
        W = weighted(u1, u3)
        for c in range(3):
            for m in range(301):
                for l in range(L):
                    v = P[c][m][F * 0 + L * f + l] * 2.0 ** (-28 - a.scale_bits) - mu * W[c, m, l]
                    n = int(round(v * 2 ** 37))
                    Q[c][m][L * f + l] = n
                    worst = max(worst, abs(n) / 2 ** 37)
        print("field", f, "max |Q|", worst, flush=True)
    out = Path(a.out); out.mkdir(parents=True, exist_ok=True)
    for c in range(3):
        for b in range(31):
            rows = Q[c][10 * b:10 * b + 10]
            if not rows: break
            (out / f"c{c}-{b:02d}.hex").write_text("".join("".join(zigzag_hex(x) for x in r) + "\n" for r in rows))
    print(json.dumps({"maxAbsQ": worst}))

if __name__ == "__main__":
    main()
