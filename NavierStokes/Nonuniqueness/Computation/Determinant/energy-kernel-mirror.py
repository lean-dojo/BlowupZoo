#!/usr/bin/env python3
"""Exact integer mirror of the energy kernel (Determinant/EnergyKernel) on the 25 stored odd fields.

For every node j <= 304 it writes OUT/nJJJ.json with the weighted sums of the four program groups
(mass programs 0-2, gradient programs 3-5, 6-8, 9-11) of every pair a <= b (the kernel's
`groupRow` times `nodeWeight`) and the largest square sum of a row (the bound of the kernel's
group checks). The tables are those of the Lean modules: data at 2^37 (`dataInt`), angular
rows `rowInt` at 2^64 (symmetric rounding of rowNum / rowDen), moments `momentFormula 64 601`, the
stored table `trigTable 304 62`. Python with gmpy2; about 11 minutes with 4 workers.

Usage: energy-kernel-mirror.py OUT [--workers 4]; then
energy-kernel-modules.py --write --nodes OUT. With --fields DIR it reads the field files DIR/jNN.json
instead of Computation/FiniteRank/Data/Odd (the shifted families of Computation/Shifted).
"""
import argparse, sys, time
from pathlib import Path
import json, os
from gmpy2 import mpz
from math import comb
from fractions import Fraction as Fr

ROOT = str(Path(__file__).resolve().parent.parent.parent)
FIELDS = ROOT + '/Computation/FiniteRank/Data/Odd'
F, M, L = 25, 300, 150
T = 2 * L
Q = 4 * L + 1

def load_fields(folder=FIELDS):
    out = []
    for a in range(F):
        d = json.load(open(Path(folder) / f'j{a:02d}.json'))
        assert d['shape'] == [M, L]
        out.append((d['precision'], d['u1'], d['u3']))
    return out

def data_ints(fields, P):
    """data[src][m][L*a + l] = 2^P srcCoeff (B a) src l m (integers)."""
    nr = [M + 1, M + 2, M + 1]
    data = [[[0] * (F * L) for _ in range(nr[s])] for s in range(3)]
    for a, (prec, u1, u3) in enumerate(fields):
        sr, ss = P - prec['u1'], P - prec['u3']
        assert sr >= 0 and ss >= 0
        for l in range(L):
            X = [u1[m * L + l] << sr for m in range(M)]
            Y = [u3[m * L + l] << ss for m in range(M)]
            ext = lambda c, m: c[m] if 0 <= m < len(c) else 0
            pred = lambda c, m: ext(c, m - 1) if m > 0 else 0
            cform = lambda ll, c, m: ext(c, m) if ll == 0 else ext(c, m) - pred(c, m)
            c3, dd = (3, 1) if l == 0 else (4, 2)
            st = [c3 * ext(X, k) + (k - 1 + dd) * pred(X, k) - (k + 1) * ext(X, k + 1)
                  for k in range(M + 1)]
            for m in range(M + 1):
                data[0][m][L * a + l] = cform(l, X, m)
                data[2][m][L * a + l] = cform(1, Y, m)
            for m in range(M + 2):
                data[1][m][L * a + l] = cform(l, st, m)
    return data

def tdist(t): return t - T if T <= t else T - t
def side(t): return 1 if T <= t else -1
def oc(l, j): return 2 * comb(2 * (l + j + 1), l + j + 1) * comb(2 * (l - j), l - j) if j <= l else 0
def conv_den(l): return 2 * 4 ** (2 * l + 1)
def mu_den(l): return 2 * ((2 * l + 1) * (2 * l + 2))

def row_num(f, l, t):
    d = tdist(t); k = d // 2
    odd = d % 2 == 1 and k < L
    if f == 0: return oc(l, k) if odd else 0
    if f == 1: return side(t) * d * oc(l, k) if odd else 0
    if f == 2: return -(side(t) * d * oc(l, k)) if odd else 0
    if f == 3: return -(d * d * oc(l, k)) if odd else 0
    if f == 4:
        return -(d * oc(l, k) + 2 * sum((2 * j + 1) * oc(l, j) for j in range(k + 1, L))) if odd else 0
    if f == 5: return side(t) if d == 2 * l + 2 else 0
    if f == 6: return l + 1 if d == 2 * l + 2 else 0
    if d == 0: return 2
    if d % 2 == 0 and d // 2 <= l: return 2
    return 1 if d == 2 * l + 2 else 0

def row_den(f, l):
    return [conv_den(l), conv_den(l), conv_den(l) * mu_den(l), conv_den(l) * mu_den(l),
            conv_den(l) * mu_den(l), 2, 1, 2][f]

def sym_round(a, b):
    """Lean `symRound`: halves away from zero."""
    if a >= 0: return (2 * a + b) // (2 * b)
    return -((2 * -a + b) // (2 * b))

def row_ints(qK, f, l):
    den = row_den(f, l)
    return [sym_round(2 ** qK * row_num(f, l, t), den) for t in range(Q)]

def moment(r0, r):
    """Lean `momentFormula` with q = Q."""
    if r + 1 == Q or (r + 1 + Q) % 2 == 1: return 0
    u = Q - 1 - r if r + 1 < Q else r + 1 - Q
    return 2 ** r0 // (u * u - 1)

TRIG = ROOT + '/Profile/Data/Trig/trig-pi-%d.hex'
TERMS = {0: [(1,0)], 1: [(4,2)], 2: [(7,5)], 3: [(2,0)], 4: [(5,2)], 5: [(8,5)], 6: [(0,1),(3,2)],
         7: [(6,5)], 8: [(3,3),(0,0)], 9: [(6,6)], 10: [(6,7)], 11: [(0,0),(3,4)]}
SIGN = {0: 1, 3: 1, 8: 1, 9: 1, 10: 1, 11: 1}
def sign(c): return SIGN.get(c, -1)
def gweight(c): return sign(c) * (4 if c >= 6 else 1)
def cweight(c): return sign(c) if c < 3 else gweight(c)
# the program groups of the node checks: the mass programs, then three groups of gradient programs
GROUPS = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11)]

def load_trig(N):
    s = open(TRIG % N).read().strip()
    return [(int(s[32*k:32*k+16], 16) - 2**63, int(s[32*k+16:32*k+32], 16) - 2**63)
            for k in range(4 * N + 1)]

def pack(vals, w):
    """Signed values as one integer sum v_k 2^(w k) (exact, no bias)."""
    x = mpz(0)
    for k in reversed(range(len(vals))):
        x = (x << w) + vals[k]
    return x

def unpack(x, w, n):
    """Inverse of pack for |v_k| < 2^(w-1)."""
    off = pack([1 << (w - 1)] * n, w)
    y = int(x + off)
    nb = (w * n + 7) // 8 + 1
    if w % 8 == 0:
        b = y.to_bytes(nb, 'little'); s = w // 8
        return [int.from_bytes(b[s*k:s*k+s], 'little') - (1 << (w - 1)) for k in range(n)]
    m = (1 << w) - 1
    return [((y >> (w * k)) & m) - (1 << (w - 1)) for k in range(n)]

class Energy:
    def __init__(self, P=37, qK=64, r0=64, N=304, w1=128, W=496, fields=FIELDS):
        self.P, self.qK, self.r0, self.N, self.w1, self.W = P, qK, r0, N, w1, W
        self.F, self.M, self.L, self.q = F, M, L, Q
        t = time.time()
        self.data = data_ints(load_fields(fields), P)
        self.dpack = [[pack(r, w1) for r in s] for s in self.data]
        self.rows = [[row_ints(qK, f, l) for l in range(self.L)] for f in range(8)]
        self.rpack = [[pack(r, W) for r in fr] for fr in self.rows]
        self.mom = [moment(r0, r) for r in range(2 * self.q - 1)]
        self.c0 = 2 ** r0
        self.trig = load_trig(N)
    def nv(self, i, f, j): return self.trig[(f * j) % (4 * self.N)][i]
    def mode(self, tr, j, m):
        if tr == 0: return self.nv(0, 2*m+1, j)
        if tr == 2:
            return -m * self.nv(0, 1 if m == 0 else 2*m-1, j) - self.nv(0, 2*m+1, j) + (m+1) * self.nv(0, 2*m+3, j)
        t = self.nv(1, 1, j)
        for k in range(m):
            t = -t - self.nv(1, 2*k+1, j) + self.nv(1, 2*k+3, j)
        return t
    def node(self, j):
        F, L, q, W = self.F, self.L, self.q, self.W
        H = {}
        for v in range(9):
            src, tr = v // 3, v % 3
            x = mpz(0)
            for m, d in enumerate(self.dpack[src]):
                x += self.mode(tr, j, m) * d
            H[v] = unpack(x, self.w1, F * L)
        xi = {}
        for a in range(F):
            for c in range(12):
                x = mpz(0)
                for (v, f) in TERMS[c]:
                    for l in range(L):
                        h = H[v][L * a + l]
                        if h: x += h * self.rpack[f][l]
                xi[(a, c)] = unpack(x, W, q)
        npack = pack(self.mom, 300)
        u = {}
        for key, x in xi.items():
            prod = pack(x, 300) * npack
            conv = unpack(prod, 300, 3 * q - 2)
            u[key] = [self.c0 * x[v] - conv[v + q - 1] for v in range(q)]
        return H, xi, u
    def sums(self, j, xi, u):
        F, q = self.F, self.q
        w = 1 if j in (0, self.N) else 2
        out = {}
        rev = {key: x[::-1] for key, x in u.items()}
        for a in range(F):
            for b in range(a, F):
                g = [sum(map(lambda s, t: s * t, xi[(a, c)], rev[(b, c)])) for c in range(12)]
                out[(a, b)] = tuple(w * sum(cweight(c) * g[c] for c in grp) for grp in GROUPS)
        return out


E = None


def _init(fields):
    global E
    E = Energy(fields=fields)


def _work(args):
    out, j = args
    path = Path(out) / f'n{j:03d}.json'
    if path.exists():
        return j
    H, xi, u = E.node(j)
    S = E.sums(j, xi, u)
    sg = max(sum(x * x for x in xi[(a, c)]) for a in range(E.F) for c in range(12))
    pairs = [[a, b] + [str(x) for x in S[(a, b)]] for a in range(E.F) for b in range(a, E.F)]
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps({'j': j, 'selfGramMax': str(sg), 'pairs': pairs}))
    tmp.rename(path)
    return j


def main():
    from multiprocessing import Pool
    ap = argparse.ArgumentParser()
    ap.add_argument('out', help='directory of the node files')
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--fields', default=FIELDS, help='directory of the field files jNN.json')
    args = ap.parse_args()
    Path(args.out).mkdir(parents=True, exist_ok=True)
    with Pool(args.workers, initializer=_init, initargs=(args.fields,)) as p:
        for _ in p.imap_unordered(_work, [(args.out, j) for j in range(304 + 1)]):
            pass


if __name__ == '__main__':
    main()
