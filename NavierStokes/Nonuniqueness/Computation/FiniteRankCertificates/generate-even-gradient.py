#!/usr/bin/env python3
"""Generate the gradient certificates of the even fields (Profile/FiniteRank/EvenOp and
Profile/FiniteRank/EvenGrad/Trace).

Usage: generate-even-gradient.py STAGE... --work=DIR [--out=ROOT]

Stages, each reading the outputs of the previous ones from DIR: `grids` evaluates in floats the
3 x 3 gradient matrices of the 19 stored even fields at the nodes beta = a pi/1212 (a <= 606),
theta = b pi/1224 (b <= 612) and writes the squared operator norms and the trace of the combined
fields (grids.npz); `moments` mirrors in exact integers the moment checks of
GradientMomentChecks for the stored and the combined fields (moments.json); `designOp` and
`designTrace` choose the bands (beta step, theta step) of the cell cover from the float grids
and the moment constants (design_op.json, design_tr.json); `certs` fixes the tested rows with
their node bounds, the band bounds, the moment bounds with a margin, the cell constants and the
radii, and checks the cell inequalities and the two budgets in exact rationals (certs.json);
`lean` writes the modules EvenOp/{Data, Field{j}Rows{c}, Swirl{n}, Field{j}, Final} and
EvenGrad/Trace/{Data, Row{a}, Moment{k}, Swirl{n}, Final} under ROOT (default the worktree;
modules.txt in DIR lists them).
"""
import json
import math
import os
import re
import sys
import textwrap
import time
from fractions import Fraction as F
from math import comb
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
WT = HERE.parents[3]
sys.path.insert(0, str(HERE))
WORK = None
OUTDIR = None


# Exact moment bounds

REPO = str(WT / 'NavierStokes/Nonuniqueness')
DATA = REPO + '/Computation/FiniteRank/Data/Even'
M, L, Dst = 300, 150, 36
W = 232

def theorem_doc(text):
    """Wrap a declaration docstring without splitting inline code."""
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    text = '`'.join(parts)
    return textwrap.fill(f'/-- {text} -/', 100, break_long_words=False,
                         break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def conv_num(l, k, LL=150):
    if k <= l + 1:
        return (1 if k == 0 else 2) * comb(2 * (l + 1 + k), l + 1 + k) * comb(2 * (l + 1 - k), l + 1 - k) * 2 ** (4 * LL - 4 * (l + 1))
    return 0

def lam(l): return 4 * ((2 * l + 2) * (2 * l + 3))
rho0 = [[(2 ** 110 * conv_num(l, k) + 2 ** 599) // 2 ** 600 for k in range(L + 1)] for l in range(L)]
rho2 = [[(2 ** 111 * k * conv_num(l, k) + lam(l) * 2 ** 599) // (lam(l) * 2 ** 600) for k in range(L + 1)] for l in range(L)]

def stored_sigma(j):
    f = json.load(open(f'{DATA}/j{j:02d}.json'))
    pr, ps = f['precision']['u1'], f['precision']['u3']
    rad = [[f['u1'][m * L + l] * 2 ** (Dst - pr) for l in range(L)] for m in range(M)]
    sw = [[f['u3'][m * L + l] * 2 ** (Dst - ps) for l in range(L)] for m in range(M)]
    r = lambda k, l: rad[k][l] if 0 <= k < M else 0
    pol = [[-(6 * r(m, l) + ((2 * m + 1) * r(m - 1, l) if m >= 1 else 0) - (2 * m + 3) * r(m + 1, l))
            for l in range(L)] for m in range(M + 1)]
    return rad, pol, sw

def evenMapZ():
    s = open(REPO + '/Profile/FiniteRank/EvenMass/MapData.lean').read()
    a = s.index('def evenMapZ'); b = s.index('(19 * j + k) 0', a)
    nums = [int(x) for x in re.findall(r'-?\d+', s[s.index('[', a):b])][:361]
    return [nums[19 * j:19 * j + 19] for j in range(19)]   # Z[j][k]

def matmul(A, B):
    An = np.array(A, dtype=object); Bn = np.array(B, dtype=object)
    return (An @ Bn).tolist()

def sqWeight(n, K):
    return (1 if n + 2 == K else 0) + 2 * (1 if n == K else 0) + (1 if abs(n - 2) == K else 0)
def radialWeight(K, m): return (2 * m + 3) * sqWeight(2 * m + 3, K) + (2 * m + 1) * sqWeight(2 * m + 1, K)

def combos(X, n, ncols):
    """R(i,k) and Q(i,k) for i < M + 3 from rows X (n rows of ncols values)."""
    S = [[0] * ncols for _ in range(n + 1)]
    for j in range(n - 1, -1, -1):
        S[j] = [S[j + 1][k] + X[j][k] for k in range(ncols)]
    R, Q = [], []
    for i in range(M + 3):
        lo = max(i - 2, 0)
        row = [0] * ncols
        for d in range(4):
            m = lo + d
            if m < n:
                w = radialWeight(2 * i + 1, m)
                if w:
                    row = [row[k] + w * X[m][k] for k in range(ncols)]
        R.append(row)
        lo = max(i - 1, 0)
        row = [0] * ncols
        for d in range(3):
            jj = lo + d
            w = 4 * sqWeight(2 * jj + 1, 2 * i + 1)
            if w and jj < n:
                row = [row[k] + w * S[jj][k] for k in range(ncols)]
        Q.append(row)
    return R, Q

def rows_weighted_sum(sig, n):
    return sum((2 * m + 2) * sum(abs(v) for v in sig[m]) for m in range(n))

def moment_bounds(rad, pol, sw, D, C0):
    X0 = matmul(rad, rho0); X2 = matmul(pol, rho2)
    R0, Q0 = combos(X0, M, L + 1); R2, Q2 = combos(X2, M + 1, L + 1)
    RS, QS = combos(sw, M, L)
    def xent(e, i, k):
        r0, q0, r2, q2 = R0[i][k], Q0[i][k], R2[i][k], Q2[i][k]
        return abs([r0, 2 * k * q0 + q2, r2, q0 + 2 * k * q2, r0 + q0 + 2 * k * q2][e])
    W1 = sum(2 * i + 1 for i in range(M + 3)); W2 = sum((2 * i + 1) ** 2 for i in range(M + 3))
    Wk = [sum((2 * k) ** b for k in range(L + 1)) for b in range(3)]
    def wsum(o):
        a, b = [1, 2, 0, 0][o], [0, 0, 1, 2][o]
        return sum((2 * i + 1) ** a for i in range(M + 3)) * Wk[b]
    q = {}
    E = D + 110
    for e, (p, r) in enumerate([(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]):
        A = [sum(xent(e, i, k) for k in range(L + 1)) for i in range(M + 3)]
        Bv = [sum(xent(e, i, k) * 2 * k for k in range(L + 1)) for i in range(M + 3)]
        Cv = [sum(xent(e, i, k) * (2 * k) ** 2 for k in range(L + 1)) for i in range(M + 3)]
        Nv = [sum((2 * i + 1) * A[i] for i in range(M + 3)), sum((2 * i + 1) ** 2 * A[i] for i in range(M + 3)),
              sum(Bv), sum(Cv)]
        for o in range(4):
            num = (Nv[o] + 4 * (2 * L + 2) * C0 * wsum(o)) * 2 ** 30
            q[(p, r, o)] = -(-num // 2 ** E)
    def sent(row, wt):
        A = [sum(abs(row[i][l]) * wt(l) for l in range(L)) for i in range(M + 3)]
        Bv = [sum(abs(row[i][l]) * wt(l) * (2 * l + 1) for l in range(L)) for i in range(M + 3)]
        Cv = [sum(abs(row[i][l]) * wt(l) * (2 * l + 1) ** 2 for l in range(L)) for i in range(M + 3)]
        return [sum((2 * i + 1) * A[i] for i in range(M + 3)), sum((2 * i + 1) ** 2 * A[i] for i in range(M + 3)),
                sum(Bv), sum(Cv), sum(A)]
    for (p, r, row, wt) in [(0, 2, QS, lambda l: 1), (2, 0, RS, lambda l: 1), (2, 1, QS, lambda l: 2 * l + 1)]:
        Nv = sent(row, wt)
        for o in range(4):
            q[(p, r, o)] = -(-(Nv[o] * 2 ** 30) // 2 ** D)
    def e12(i):
        T = [0] * (L + 2)
        for k in range(L - 1, -1, -1):
            T[k] = T[k + 1] + QS[i][k]
        return [abs(T[k] + T[k + 1]) for k in range(L + 1)]
    E12 = [e12(i) for i in range(M + 3)]
    A = [sum(E12[i]) for i in range(M + 3)]
    Bv = [sum(E12[i][k] * (2 * k + 1) for k in range(L + 1)) for i in range(M + 3)]
    Cv = [sum(E12[i][k] * (2 * k + 1) ** 2 for k in range(L + 1)) for i in range(M + 3)]
    Nv = [sum((2 * i + 1) * A[i] for i in range(M + 3)), sum((2 * i + 1) ** 2 * A[i] for i in range(M + 3)),
          sum(Bv), sum(Cv)]
    for o in range(4):
        q[(1, 2, o)] = -(-(Nv[o] * 2 ** 30) // 2 ** D)
    return q

def combined_sigma(k, Z, stored):
    def comb(arrs):
        n = len(arrs[0])
        return [[sum(Z[j][k] * arrs[j][m][l] for j in range(19)) for l in range(L)] for m in range(n)]
    return comb([s[0] for s in stored]), comb([s[1] for s in stored]), comb([s[2] for s in stored])


def moments():
    import time
    C0st = 1945122047616800
    out = {}
    stored = [stored_sigma(j) for j in range(19)]
    t0 = time.time()
    for j in range(19):
        rad, pol, sw = stored[j]
        assert max(rows_weighted_sum(rad, M), rows_weighted_sum(pol, M + 1), rows_weighted_sum(sw, M)) <= C0st
        q = moment_bounds(rad, pol, sw, Dst, C0st)
        out[f's{j}'] = {f'{p}{r}{o}': v for (p, r, o), v in q.items()}
        print('s', j, round(time.time() - t0), flush=True)
    Z = evenMapZ()
    comb = [combined_sigma(k, Z, stored) for k in range(19)]
    C0c = max(max(rows_weighted_sum(c[0], M), rows_weighted_sum(c[1], M + 1), rows_weighted_sum(c[2], M)) for c in comb)
    out['C0c'] = C0c
    for k in range(19):
        rad, pol, sw = comb[k]
        q = moment_bounds(rad, pol, sw, 76, C0c)
        out[f'c{k}'] = {f'{p}{r}{o}': v for (p, r, o), v in q.items()}
        print('c', k, round(time.time() - t0), flush=True)
    json.dump(out, open(WORK / 'moments.json', 'w'))


# Float grids

def grids():
    import trig_tables as tt
    D = HERE.parent / 'FiniteRank/Data/Even'
    def load(j):
        d = json.loads((D / f'j{j:02d}.json').read_text())
        M, L = d['shape']
        return {k: np.array(d[k], dtype=float).reshape(M, L) / 2.0 ** d['precision'][k] for k in ('u1', 'u3')}
    s = 22.0; conv = tt.conversion_matrix(150)
    NB, NT = 606, 612
    b = np.arange(NB + 1) * math.pi / (2 * NB); t = np.arange(NT + 1) * math.pi / (2 * NT)
    G = np.zeros((19, NB + 1, NT + 1, 3, 3), dtype=np.float64)
    t0 = time.time()
    for j in range(19):
        f = load(j)
        T = tt.gradient_tables(s, tt.decaying_velocity_tables(f['u1'], f['u3'], conv))
        for a in range(3):
            for c in range(3):
                G[j, :, :, a, c] = tt.evaluate(T[a][c], b, t)
        G[j, :, :, 2, 2] = -(G[j, :, :, 0, 0] + G[j, :, :, 1, 1])
        print(j, round(time.time() - t0), flush=True)
    op2 = (np.linalg.svd(G.reshape(-1, 3, 3), compute_uv=False)[:, 0] ** 2).reshape(19, NB + 1, NT + 1)
    Z = np.array(evenMapZ(), dtype=float) / 2 ** 40      # Z[j][k]
    Gc = np.einsum('jk,jbtpq->kbtpq', Z, G)
    trace = (Gc ** 2).sum(axis=(0, 3, 4))
    np.savez(WORK / 'grids.npz', op2=op2.astype(np.float32), trace=trace)
    print('max op2', op2.max(axis=(1, 2)).round(5).tolist())
    print('max trace', trace.max(), np.unravel_index(trace.argmax(), trace.shape))


# Band designs

def design(mode):
    g = np.load(WORK / 'grids.npz'); op2 = g['op2'].astype(float); trace = g['trace']
    mom = json.load(open(WORK / 'moments.json'))
    NB, NT = 606, 612
    hb0, ht0 = math.pi / (2 * NB), math.pi / (2 * NT)
    PIU = 3.1416
    def consts(keys):
        f = lambda key, p, r, o: mom[key][f'{p}{r}{o}'] / 2 ** 30 / 176
        A1 = sum(f(k, p, r, 0) ** 2 for k in keys for p in range(3) for r in range(3))
        A2 = sum(f(k, p, r, 2) ** 2 for k in keys for p in range(3) for r in range(3))
        B1 = math.sqrt(sum(f(k, p, r, 1) ** 2 for k in keys for p in range(3) for r in range(3)))
        B2 = math.sqrt(sum(f(k, p, r, 3) ** 2 for k in keys for p in range(3) for r in range(3)))
        return A1 * 1.000001, A2 * 1.000001, B1 * 1.000001, B2 * 1.000001
    strides = [d for d in range(1, 613) if 612 % d == 0 and d <= 36]
    bsteps = [1, 2, 3, 4, 6, 8, 12, 16]
    def band_design(F, A, rho, row_cost, node_cost, bandw=24, min_stride=1, vrel=1 + 1e-6):
        A1, A2, B1, B2 = A
        bands = []; cost = 0.0; rows = set(); nodes = 0
        a = 0
        while a < NB:
            Aend = min(a + bandw, NB)
            best = None
            for sb in bsteps:
                if (Aend - a) % sb: continue
                bidx = list(range(a, Aend + 1, sb)); hb = sb * PIU / (2 * NB)
                for st in strides:
                    if st < min_stride: continue
                    tidx = list(range(0, NT + 1, st)); ht = st * PIU / (2 * NT)
                    E = (hb ** 2 * B1 + ht ** 2 * B2) / 4
                    if E >= rho: continue
                    V = F[np.ix_(bidx, tidx)].max() * vrel
                    if V + (hb ** 2 * A1 + ht ** 2 * A2) / 4 + E * rho <= rho ** 2:
                        newrows = [x for x in bidx if x not in rows]
                        c = len(newrows) * row_cost + len(bidx) * len(tidx) * node_cost
                        if best is None or c < best[0]: best = (c, sb, st, bidx, len(tidx))
            if best is None: return None
            c, sb, st, bidx, nt = best
            bands.append((a, Aend, sb, st)); cost += c; rows |= set(bidx); nodes += len(bidx) * nt
            a = Aend
        return dict(bands=bands, cost=cost, rows=len(rows), nodes=nodes)
    if mode == 'op':
        budget = 4 * 3.14 * (51 / 200) ** 2 - 1e-4
        sup = op2.max((1, 2))
        res = {}
        cache = {}
        def cost(j, dl):
            key = (j, round(dl, 10))
            if key not in cache:
                cache[key] = band_design(op2[j], consts([f's{j}']), math.sqrt(sup[j] + dl), 0.130, 0.00021)
            return cache[key]
        cands = {j: sorted(set([sup[j] * f for f in np.geomspace(0.01, 1.0, 16)] + list(np.geomspace(2e-4, 0.06, 16)))) for j in range(19)}
        best = None
        for lam in np.geomspace(1, 1e4, 30):
            pick = {}; S = sum(sup); C = 0; ok = True
            for j in range(19):
                opts = [(cost(j, dl)['cost'] + lam * dl, dl) for dl in cands[j] if cost(j, dl)]
                if not opts: ok = False; break
                _, dl = min(opts); pick[j] = dl; S += dl; C += cost(j, dl)['cost']
            if ok and S <= budget and (best is None or C < best[0]): best = (C, S, pick)
        C, S, pick = best
        out = {}
        tot_rows = 0; tot_mod = 0
        for j in range(19):
            d = cost(j, pick[j]); rho2 = sup[j] + pick[j]
            mods = math.ceil(d['cost'] / 4.9)
            out[j] = dict(rho2=rho2, **d, modules=mods)
            tot_rows += d['rows']; tot_mod += mods
            print(j, round(rho2, 5), d['rows'], d['nodes'], round(d['cost'], 2), mods)
        print('total GB', round(C, 1), 'sum rho2', round(S, 6), 'budget', round(budget, 6), 'rows', tot_rows, 'modules', tot_mod)
        json.dump(out, open(WORK / 'design_op.json', 'w'))
    else:
        keys = [f'c{k}' for k in range(19)]
        A = consts(keys)
        print('trace consts', [round(x, 1) for x in A])
        budget = 4 * 3.14 * 0.311 ** 2 - 1e-4
        sup = trace.max()
        best = None
        for dl in np.geomspace(0.01, budget - sup, 25):
            d = band_design(trace, A, math.sqrt(sup + dl), 1.0, 0.0, min_stride=2)
            if d and (best is None or d['rows'] < best[1]['rows'] or (d['rows'] == best[1]['rows'] and dl < best[0])):
                best = (dl, d)
            print(round(dl, 4), d and d['rows'], d and d['nodes'])
        dl, d = best
        print('chosen m', sup + dl, 'rows', d['rows'], 'nodes', d['nodes'])
        json.dump(dict(m=sup + dl, **d), open(WORK / 'design_tr.json', 'w'))


# Exact certificate data

SC = 2 ** 60 * 176
PIU = F(31416, 10000)
NB, NT = 606, 612
coeffBound = 1945122047616800
combinedC0 = 914213347768112788346281928

etaQ = 2 ** 60 * (8 * F(coeffBound, 2 ** 36) * (F(45150, 2 ** 62) + (1 + F(1, 2 ** 62)) * F(1, 2 ** 46))) + 1
vbQ = 8 * F(coeffBound, 2 ** 36) * 45150
etaCQ = 2 ** 60 * (8 * F(combinedC0, 2 ** 76) * (F(45150, 2 ** 62) + (1 + F(1, 2 ** 62)) * F(1, 2 ** 46))) + 1
vbCQ = 8 * F(combinedC0, 2 ** 76) * 45150

def vertexQ(s):
    return ((s + 3 * (3 * etaQ + 1 + vbQ / 4)) / (2 ** 60 * (8 * 22))) ** 2

def traceVertexQ(s):
    return ((s + F(1308, 100) * (3 * etaCQ + 1 + vbCQ / 4)) / (2 ** 60 * (8 * 22))) ** 2

def momentQ(qs, p, q, o):
    return F(qs[4 * (3 * p + q) + o], 2 ** 30 * 176)

def qlist(mom, key):
    out = []
    for p in range(3):
        for r in range(3):
            for o in range(4):
                v = mom[key][f'{p}{r}{o}']
                out.append(v + v // 10 ** 6 + 1)
    return out

def up6(x):
    return F(-((-x.numerator * 10 ** 6) // x.denominator), 10 ** 6)

def sqrt_up6(x):
    b = F(math.isqrt(int(x * 10 ** 12)) + 1, 10 ** 6)
    while b * b < x:
        b += F(1, 10 ** 6)
    return b

def consts(qss):
    S = [sum(momentQ(qs, p, q, o) ** 2 for qs in qss for p in range(3) for q in range(3))
         for o in range(4)]
    return up6(S[0]), up6(S[2]), sqrt_up6(S[1]), sqrt_up6(S[3])

def cell_ok(A1, A2, B1, B2, rho, V, band):
    hb = band[2] * PIU / (2 * NB); ht = band[3] * PIU / (2 * NT)
    E = (hb ** 2 * B1 + ht ** 2 * B2) / 4
    return V + (hb ** 2 * A1 + ht ** 2 * A2) / 4 + E * rho <= rho ** 2 and E < rho

def rho_needed(A1, A2, B1, B2, V, band):
    hb = band[2] * float(PIU) / (2 * NB); ht = band[3] * float(PIU) / (2 * NT)
    E = (hb ** 2 * float(B1) + ht ** 2 * float(B2)) / 4
    a = float(V) + (hb ** 2 * float(A1) + ht ** 2 * float(A2)) / 4
    return (E + math.sqrt(E * E + 4 * a)) / 2

def node_sigma(v):
    return int(math.ceil(SC * math.sqrt(max(v, 0.0)) * (1 + 1e-5))) + 10 ** 11

def rows_and_sigmas(grid, bands):
    need = {}
    for (a0, a1, sb, st) in bands:
        for a in range(a0, a1 + 1, sb):
            need.setdefault(a, []).append(st)
    rows = {}
    for a, sts in need.items():
        s = 0
        for t in sts:
            s = math.gcd(s, t)
        rows[a] = (a, s, node_sigma(float(grid[a, ::s].max())))
    sig = []
    for (a0, a1, sb, st) in bands:
        sig.append((a0, max(rows[a][2] for a in range(a0, a1 + 1, sb))))
    return [rows[a] for a in sorted(rows)], sig

def solve(grid, bands, qss, vfun):
    rows, sig = rows_and_sigmas(grid, bands)
    A1, A2, B1, B2 = consts(qss)
    sd = dict(sig)
    r = max(rho_needed(A1, A2, B1, B2, vfun(sd[b[0]]), b) for b in bands)
    rho = F(math.ceil(r * 10 ** 6) + 1, 10 ** 6)
    while not all(cell_ok(A1, A2, B1, B2, rho, vfun(sd[b[0]]), b) for b in bands):
        rho += F(1, 10 ** 6)
    return dict(rows=rows, sigmas=sig, bands=[tuple(b) for b in bands], A=(A1, A2, B1, B2),
                rho=rho)

def chunks(rows, cap=4.4):
    out, cur, c = [], [], 0.0
    for r in rows:
        w = 0.13 + 0.00021 * (612 // r[1] + 1)
        if cur and c + w > cap:
            out.append(cur); cur, c = [], 0.0
        cur.append(r); c += w
    if cur:
        out.append(cur)
    return out


def certs():
    g = np.load(WORK / 'grids.npz'); op2 = g['op2'].astype(float); trace = g['trace']
    mom = json.load(open(WORK / 'moments.json'))
    dop = json.load(open(WORK / 'design_op.json')); dtr = json.load(open(WORK / 'design_tr.json'))
    res = {'op': {}, 'tr': None}
    total = F(0); nmod = 0
    for j in range(19):
        qs = qlist(mom, f's{j}')
        d = solve(op2[j], dop[str(j)]['bands'], [qs], vertexQ)
        d['qs'] = qs; d['chunks'] = chunks(d['rows'])
        res['op'][j] = d; total += d['rho'] ** 2; nmod += len(d['chunks'])
        print(j, float(d['rho'] ** 2), dop[str(j)]['rho2'], len(d['rows']), len(d['chunks']),
              flush=True)
    bud = 4 * F(31415, 10000) * F(51, 200) ** 2
    print('op sum rho^2', float(total), 'budget', float(bud), total <= bud, 'row modules', nmod)
    qsc = [qlist(mom, f'c{k}') for k in range(19)]
    d = solve(trace, dtr['bands'], qsc, traceVertexQ)
    d['qs'] = qsc
    res['tr'] = d
    m = d['rho'] ** 2
    budT = 4 * F(31415, 10000) * F(311, 1000) ** 2
    print('trace m', float(m), 'budget', float(budT), m <= budT, 'rows', len(d['rows']))
    def enc(o):
        if isinstance(o, F):
            return [o.numerator, o.denominator]
        raise TypeError
    json.dump(res, open(WORK / 'certs.json', 'w'), default=enc)


# Lean modules

def lean():
    OUT = str(OUTDIR or WT)
    PKG = 'NavierStokes.Nonuniqueness.Profile.FiniteRank'
    DIR = 'NavierStokes/Nonuniqueness/Profile/FiniteRank'
    HEAD = '''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

'''
    NS_OP = 'NavierStokes.Nonuniqueness.FiniteRank.EvenOp'
    NS_TR = 'NavierStokes.Nonuniqueness.FiniteRank.EvenGrad'
    written = []

    def write(rel, imports, doc, body, ns, opens='', noncomputable=False):
        path = os.path.join(OUT, DIR, rel + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        s = HEAD + ''.join(f'public import {i}\n' for i in imports) + '\n/-!\n' + doc.strip() + '\n-/\n\n'
        s += '@[expose] public noncomputable section\n\n' if noncomputable else '@[expose] public section\n\n'
        s += f'namespace {ns}\n\n' + (opens + '\n\n' if opens else '') + body.strip() + f'\n\nend {ns}\n'
        for n, line in enumerate(s.splitlines()):
            assert len(line) <= 100, (rel, n, line)
            assert '\u2014' not in line
        open(path, 'w').write(s)
        written.append(PKG + '.' + rel.replace('/', '.'))

    def wrap(items, indent='  ', width=100, sep=', '):
        lines, cur = [], indent
        for k, it in enumerate(items):
            piece = it + (sep.rstrip() if k + 1 < len(items) else '')
            if len(cur) + len(piece) + 1 > width and cur.strip():
                lines.append(cur.rstrip()); cur = indent
            cur += piece + ' '
        lines.append(cur.rstrip())
        return '\n'.join(lines)

    def tup(t):
        return '(' + ', '.join(str(x) for x in t) + ')'

    def q(x):
        x = F(*x) if isinstance(x, list) else x
        return f'{x.numerator} / {x.denominator}' if x.denominator != 1 else str(x.numerator)

    def nat_list_lit(xs, indent='    '):
        return '[' + wrap([str(x) for x in xs], indent=indent).lstrip() + ']'

    def tuple_list(ts, indent='  '):
        return '[\n' + wrap([tup(t) for t in ts], indent=indent) + ']'

    C = json.load(open(WORK / 'certs.json'))
    op, tr = C['op'], C['tr']
    KER = 'set_option maxRecDepth 100000 in\n'

    # ---------------- even_operator ----------------
    rows_by_field = {}
    data_rows = ',\n'.join('  ' + nat_list_lit(op[str(j)]['qs']) for j in range(19))
    rho_items = [q(op[str(j)]['rho']) for j in range(19)]
    write('EvenOp/Data', [f'{PKG}.EvenOp.Assembly'], '''
# Moment bounds and radii of the gradients of the stored even fields

The moment bounds `opQs j` of the trace tables of the stored even field `j` (entry
`4 (3 p + q) + o` for the moment of order `o` of the entry `(p, q)`) and the bounds `opRho` of the
operator norms of the derivatives of their velocities off the origin.
''', f'''
/-- The moment bounds of the trace tables of the stored even fields, `36` for each field. -/
def opMomentData : List (List ℕ) := [
{data_rows}]

/-- The moment bounds of the trace tables of the stored even field `j`. -/
def opQs (j i : ℕ) : ℕ := (opMomentData.getD j []).getD i 0

/-- The bounds of the operator norms of the derivatives of the velocities of the stored even
fields. -/
def opRho : List ℚ := [
{wrap(rho_items)}]
''', NS_OP)

    for j in range(19):
        d = op[str(j)]
        names = []
        for c, ch in enumerate(d['chunks']):
            name = f'field{j:02d}Rows{c + 1}'
            names.append((name, f'EvenOp/Field{j:02d}Rows{c + 1}'))
            lo, hi = ch[0][0], ch[-1][0]
            write(f'EvenOp/Field{j:02d}Rows{c + 1}', [f'{PKG}.EvenOp.Assembly'], f'''
# Node tests of the stored even field {j}, rows {lo} to {hi}

The node tests of the tested `β` rows `{lo} ≤ a ≤ {hi}` of the stored even field {j} pass.
''', f'''
/-- The tested `β` rows `(a, s, σ)` of the stored even field {j} with `{lo} ≤ a ≤ {hi}`. -/
def {name} : List (ℕ × ℕ × ℕ) := {tuple_list(ch)}

{KER}{theorem_doc(
    f'Every tested row `(a, s, σ)` of stored field `{j}` in `{name}`, with `{lo} ≤ a ≤ {hi}`, '
    f'satisfies the β-index guard and the spectral node tests at θ stride `s` with squared '
    f'target `σ^2`.')}theorem {name}_all : {name}.all (evenOpRowCheck {j}) = true := by decide +kernel
''', NS_OP)
        rows_by_field[j] = names

    swirl_groups = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11], [12, 13, 14], [15, 16], [17, 18]]
    for n, grp in enumerate(swirl_groups):
        body = '\n\n'.join(f'{KER}' + theorem_doc(
            f'The swirl array of stored even field `{j}` satisfies its four '
            f'gradient moment budgets `opQs {j}` at bound scale `2^30`, with coefficient '
            f'scale `2^36`.') + f'theorem field{j:02d}MomentS : evenOpMomentS {j} (opQs {j}) = true := by\n'
                           f'  decide +kernel' for j in grp)
        write(f'EvenOp/Swirl{n}', [f'{PKG}.EvenOp.Data'], f'''
# Swirl moment checks of the stored even fields {grp[0]} to {grp[-1]}

The moment checks of the swirl arrays of the stored even fields {grp[0]} to {grp[-1]} pass.
''', body, NS_OP)

    OPENS_OP = '''open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank'''
    for j in range(19):
        d = op[str(j)]
        A1, A2, B1, B2 = [q(x) for x in d['A']]
        n = [k for k, grp in enumerate(swirl_groups) if j in grp][0]
        imps = [f'{PKG}.EvenOp.Data', f'{PKG}.EvenOp.Swirl{n}'] + [f'{PKG}.' + p.replace('/', '.')
                                                                   for _, p in rows_by_field[j]]
        rows_def = ' ++ '.join(nm for nm, _ in rows_by_field[j])
        simp_rows = ', '.join(f'{nm}_all' for nm, _ in rows_by_field[j])
        body = f'''
/-- The tested `β` rows of the stored even field {j}. -/
def field{j:02d}Rows : List (ℕ × ℕ × ℕ) :=
{wrap(rows_def.split(' ++ '), indent='  ', sep=' ++')}

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field {j}. -/
def field{j:02d}Bands : List (ℕ × ℕ × ℕ × ℕ) := {tuple_list(d['bands'])}

/-- The node bounds of the bands of the stored even field {j}, keyed by their first row. -/
def field{j:02d}Sigmas : List (ℕ × ℕ) := {tuple_list(d['sigmas'])}

{KER}{theorem_doc(
    f'The radial and polar arrays of stored even field `{j}` satisfy the four gradient '
    f'moment budgets `opQs {j}` at bound scale `2^30`, using 127-bit rows with coefficient '
    f'scale `2^36`.')}theorem field{j:02d}MomentX : evenOpMomentX {j} (opQs {j}) = true := by decide +kernel

{theorem_doc(
    f'Every stored test row of field `{j}` satisfies its β-index guard and spectral tests of '
    f'the rounded gradient matrices at the selected θ nodes.')}theorem field{j:02d}Rows_all : field{j:02d}Rows.all (evenOpRowCheck {j}) = true := by
  simp only [field{j:02d}Rows, List.all_append,
{wrap(simp_rows.split(', ') + ['Bool.and_self]'], indent='    ')}

{KER}{theorem_doc(
    f'The bands of field `{j}` cover the quadrant grid; the row assignments, four moment '
    f'sums and nonnegative radius are certified, and every interpolation cell fits '
    f'`opRho.getD {j} 0`.')}theorem field{j:02d}Cover : bandsCover 606 612 field{j:02d}Bands = true ∧
    bandRowsCheck field{j:02d}Bands field{j:02d}Sigmas field{j:02d}Rows = true ∧
    momentSumsCheck (opQs {j})
{wrap([f'({A1})', f'({A2})', f'({B1})', f'({B2}) = true ∧'], indent='      ', sep='')}
    0 ≤ opRho.getD {j} 0 ∧
    field{j:02d}Bands.all (fun b ↦ cellCheck 606 612
{wrap([f'({A1})', f'({A2})', f'({B1})', f'({B2})'], indent='      ', sep='')}
      (opRho.getD {j} 0) (vertexQ ((field{j:02d}Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field {j}. -/
theorem norm_fderiv_storedEvenField{j:02d}_le {{x : ℝ^3}} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField {j}).cartesianVelocity x‖ ≤ ((opRho.getD {j} 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le {j} field{j:02d}MomentX field{j:02d}MomentS field{j:02d}Rows_all
    field{j:02d}Cover.1 field{j:02d}Cover.2.1 field{j:02d}Cover.2.2.1 field{j:02d}Cover.2.2.2.1
    field{j:02d}Cover.2.2.2.2 hx
'''
        write(f'EvenOp/Field{j:02d}', imps, f'''
# The operator norm of the gradient of the stored even field {j}

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field {j} off the origin by `opRho.getD {j} 0`
(`norm_fderiv_storedEvenField{j:02d}_le`).
''', body, NS_OP, opens=OPENS_OP, noncomputable=True)

    fin_exacts = '\n'.join(f'  · exact norm_fderiv_storedEvenField{j:02d}_le hx' for j in range(19))
    total = sum(F(*op[str(j)]['rho']) ** 2 for j in range(19))
    assert total <= F(817104, 10 ** 6)
    write('EvenOp/Final', [f'{PKG}.EvenOp.Field{j:02d}' for j in range(19)] +
          [f'{PKG}.FrozenEvenFields', 'NavierStokes.Nonuniqueness.Profile.FrozenParameters',
           'Mathlib.Analysis.Real.Pi.Bounds'], f'''
# Pointwise operator-norm bounds of the derivatives of the even fields

The stored even fields have `‖D u_j(x)‖ ≤ ρ_j` off the origin with `ρ_j = opRho.getD j 0`
(`norm_fderiv_storedEvenField_le_opRho`) and `∑ⱼ ρ_j² ≤ 0.817104`, the sum being about
{float(total):.6f} (`sum_sq_opRho_le`). With the factor `(4π)^(-1/2)` of `frozenEvenFields` this
gives the field `even_operator` of the certificates with `Aⱼ = (4π)^(-1/2) ρ_j`, since
`0.817104 ≤ 4 · 3.1415 · (51/200)²` (`even_operator_frozenEvenFields`).
''', f'''
/-- The operator norm of the derivative of the velocity of a stored even field. -/
theorem norm_fderiv_storedEvenField_le_opRho (j : Fin 19) {{x : ℝ^3}} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField j).cartesianVelocity x‖ ≤ ((opRho.getD j 0 : ℚ) : ℝ) := by
  fin_cases j
{fin_exacts}

{KER}{theorem_doc(
    'The sum of the squared operator-norm radii of the 19 stored even fields is at most '
    '`817104 / 1000000`.')}theorem sum_sq_opRho_le :
    (∑ j ∈ Finset.range 19, (opRho.getD j 0) ^ 2 : ℚ) ≤ 817104 / 1000000 := by
  decide +kernel

/-- The field `even_operator` of the certificates for the even fields of the correction. -/
theorem even_operator_frozenEvenFields : ∃ A : Fin 19 → ℝ,
    (∀ j x, x ≠ 0 → ‖fderiv ℝ (frozenEvenFields j).cartesianVelocity x‖ ≤ A j) ∧
      ∑ j, A j ^ 2 ≤ (Frozen.operatorNorm : ℝ) ^ 2 := by
  have hc := Ball.eigenvectorNormalization_pos
  refine ⟨fun j ↦ Ball.eigenvectorNormalization * ((opRho.getD j 0 : ℚ) : ℝ),
    fun j x hx ↦ ?_, ?_⟩
  · simp only [cartesianVelocity_frozenEvenFields, fderiv_const_smul_field, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_storedEvenField_le_opRho j hx) hc.le
  · simp only [mul_pow, ← Finset.mul_sum, Ball.eigenvectorNormalization_sq]
    have hs : ∑ j : Fin 19, ((opRho.getD j 0 : ℚ) : ℝ) ^ 2 ≤ 817104 / 1000000 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((opRho.getD j 0 : ℚ) : ℝ) ^ 2)]
      have h := (Rat.cast_le (K := ℝ)).mpr sum_sq_opRho_le
      push_cast at h
      exact h
    have hpi := Real.pi_gt_d4
    rw [inv_mul_le_iff₀ (by positivity)]
    refine hs.trans ?_
    norm_num [Frozen.operatorNorm]
    linarith
''', NS_OP, opens=OPENS_OP, noncomputable=True)

    # ---------------- hT ----------------
    qs_rows = ',\n'.join('  ' + nat_list_lit(tr['qs'][k]) for k in range(19))
    write('EvenGrad/Trace/Data', [f'{PKG}.EvenGrad.Trace.Assembly'], '''
# Moment bounds of the trace tables of the combined even fields

The moment bounds `traceQs k` of the trace tables of the combined even field `k` (entry
`4 (3 p + q) + o` for the moment of order `o` of the entry `(p, q)`).
''', f'''
/-- The moment bounds of the trace tables of the combined even fields, `36` for each field. -/
def traceMomentData : List (List ℕ) := [
{qs_rows}]

/-- The moment bounds of the trace tables of the combined even field `k`. -/
def traceQs (k i : ℕ) : ℕ := (traceMomentData.getD k []).getD i 0
''', NS_TR)

    for r in tr['rows']:
        a = r[0]
        write(f'EvenGrad/Trace/Row{a:03d}', [f'{PKG}.EvenGrad.Trace.Assembly'], f'''
# Trace test of the combined even fields at the `β` row {a}

The summed squared node matrices of the 19 combined even fields at the `β` row {a} and the `θ`
nodes of stride {r[1]} are at most `σ²` for `σ = {r[2]}`.
''', f'''
{KER}{theorem_doc(
    f'At β row `{a}` and θ stride `{r[1]}`, the sum of squared integer entries of the '
    f'19 combined gradient node matrices is at most `{r[2]}^2`.')}theorem traceRow{a:03d}_check : traceRowCheck {tup(r)} = true := by
  decide +kernel
''', NS_TR)

    for k in range(19):
        write(f'EvenGrad/Trace/Moment{k:02d}', [f'{PKG}.EvenGrad.Trace.Data'], f'''
# Moment checks of the combined even field {k}

The coefficient sums and the moment checks of the radial and polar arrays of the combined even
field {k} pass.
''', f'''
{KER}{theorem_doc(
    f'Combined field `{k}` satisfies the weighted coefficient budget `combinedC0` and its '
    f'four radial/polar gradient-moment budgets `traceQs {k}` at bound scale `2^30`, using '
    f'175-bit rows at coefficient scale `2^76`.')}theorem traceMomentX{k:02d} : traceMomentX {k} (traceQs {k}) = true := by
  decide +kernel
''', NS_TR)

    for n, grp in enumerate(swirl_groups):
        body = '\n\n'.join(f'{KER}' + theorem_doc(
            f'The swirl array of combined field `{k}` satisfies its four gradient moment budgets '
            f'`traceQs {k}` at bound scale `2^30`, with coefficient scale `2^76`.') + f'theorem traceMomentS{k:02d} : traceMomentS {k} (traceQs {k}) = true := by\n'
                           f'  decide +kernel' for k in grp)
        write(f'EvenGrad/Trace/Swirl{n}', [f'{PKG}.EvenGrad.Trace.Data'], f'''
# Swirl moment checks of the combined even fields {grp[0]} to {grp[-1]}

The moment checks of the swirl arrays of the combined even fields {grp[0]} to {grp[-1]} pass.
''', body, NS_TR)

    A1, A2, B1, B2 = [q(x) for x in tr['A']]
    rho = q(tr['rho']); m = F(*tr['rho']) ** 2
    row_simp = ', '.join(f'traceRow{r[0]:03d}_check' for r in tr['rows'])
    mx = ', '.join(f'traceMomentX{k:02d}' for k in range(19))
    ms = ', '.join(f'traceMomentS{k:02d}' for k in range(19))
    body = f'''
/-- The tested `β` rows `(a, s, σ)` of the trace of the combined even fields. -/
def traceRows : List (ℕ × ℕ × ℕ) := {tuple_list(tr['rows'])}

/-- The bands `(a₀, a₁, s_β, s_θ)` of the trace of the combined even fields. -/
def traceBands : List (ℕ × ℕ × ℕ × ℕ) := {tuple_list(tr['bands'])}

/-- The node bounds of the bands of the trace, keyed by their first row. -/
def traceSigmas : List (ℕ × ℕ) := {tuple_list(tr['sigmas'])}

/-- The bound of the square root of the trace of the combined even fields. -/
def traceRho : ℚ := {rho}

{theorem_doc(
    'Every stored trace row satisfies its β-index guard and joint squared-matrix tests '
    'for all 19 combined fields at the selected θ nodes.')}theorem traceRows_all : traceRows.all traceRowCheck = true := by
  simp only [traceRows, List.all_cons, List.all_nil,
{wrap(row_simp.split(', '), indent='    ')}, Bool.and_self]

{theorem_doc(
    'All 19 combined fields satisfy the weighted coefficient budget and radial/polar '
    'gradient-moment budgets `traceQs`, with coefficient scale `2^76`.')}theorem traceMomentX_all : ∀ c < 19, traceMomentX c (traceQs c) = true := by
  intro c hc
  interval_cases c
  exacts [
{wrap(mx.split(', '), indent='    ')}]

{theorem_doc(
    'All 19 combined swirl arrays satisfy their four gradient-moment budgets `traceQs` '
    'at bound scale `2^30`.')}theorem traceMomentS_all : ∀ c < 19, traceMomentS c (traceQs c) = true := by
  intro c hc
  interval_cases c
  exacts [
{wrap(ms.split(', '), indent='    ')}]

{KER}{theorem_doc(
    'The trace bands cover the quadrant grid; their test rows, aggregated moment sums and '
    'nonnegative radius are certified, and every interpolation cell fits `traceRho`.')}theorem traceCover : bandsCover 606 612 traceBands = true ∧
    bandRowsCheck traceBands traceSigmas traceRows = true ∧
    traceSumsCheck traceQs
{wrap([f'({A1})', f'({A2})', f'({B1})', f'({B2}) = true ∧'], indent='      ', sep='')}
    0 ≤ traceRho ∧
    traceBands.all (fun b ↦ cellCheck 606 612
{wrap([f'({A1})', f'({A2})', f'({B1})', f'({B2})'], indent='      ', sep='')}
      traceRho (traceVertexQ ((traceSigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- **The summed squared gradient tables of the combined even fields on the quadrant.** -/
theorem sum_sq_gradientTrig_combined_le_traceRho :
    ∀ β ∈ Set.Icc 0 (Real.pi / 2), ∀ θ ∈ Set.Icc 0 (Real.pi / 2),
      ∑ c ∈ Finset.range 19, ∑ p : Fin 3, ∑ q : Fin 3,
        ((combinedEvenField c).gradientTrig p q).eval β θ ^ 2 ≤ (traceRho : ℝ) ^ 2 :=
  sum_sq_gradientTrig_combined_le_of_checks traceMomentX_all traceMomentS_all traceRows_all
    traceCover.1 traceCover.2.1 traceCover.2.2.1 traceCover.2.2.2.1 traceCover.2.2.2.2

{theorem_doc(
    'The squared trace radius divided by `4π` is at most `(311 / 1000)^2`, the normalized '
    'gradient-map budget.')}theorem traceRho_sq_div_le : (traceRho : ℝ) ^ 2 / (4 * Real.pi) ≤ (311 / 1000) ^ 2 := by
  have hpi := Real.pi_gt_d4
  rw [div_le_iff₀ (by positivity)]
  norm_num [traceRho]
  linarith

/-- **The field `hgrad` for the frozen even fields**, given the enclosure of the ball Gram matrix
of the capture vectors used for `hmap`. -/
theorem gradientNorm_frozenEvenFields_le
    (hH : ∀ i j, |evenCaptureGramIntegral i j - (evenGramCenter i j : ℝ) / 2 ^ 60| ≤ 1 / 2 ^ 14)
    (g : PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)) :
    ∀ᵐ x ∂MeasureTheory.volume, gradientNorm (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (frozenEvenFields j).velocityH1 (frozenEvenFields_scale_pos j)) x ≤
        (Frozen.gradientMapNorm : ℝ) * ‖g‖ :=
  gradientNorm_frozenEvenFields_le_of_tables hH sum_sq_gradientTrig_combined_le_traceRho
    traceRho_sq_div_le g
'''
    write('EvenGrad/Trace/Final', [f'{PKG}.EvenGrad.Trace.Data'] +
          [f'{PKG}.EvenGrad.Trace.Row{r[0]:03d}' for r in tr['rows']] +
          [f'{PKG}.EvenGrad.Trace.Moment{k:02d}' for k in range(19)] +
          [f'{PKG}.EvenGrad.Trace.Swirl{n}' for n in range(len(swirl_groups))] +
          [f'{PKG}.EvenGrad.Bound', 'Mathlib.Analysis.Real.Pi.Bounds'], f'''
# The summed squared gradient tables of the combined even fields

The trace tests of {len(tr['rows'])} `β` rows, the moment checks of the 19 combined even fields, a
cover of the quarter plane by bands and the cell inequalities give
`∑ₖ ∑_{{p,q}} G^{{(k)}}_{{pq}}(β, θ)² ≤ ρ²` on the quadrant with `ρ = traceRho`, `ρ²` about
{float(m):.6f} (`sum_sq_gradientTrig_combined_le_traceRho`), and `ρ² / (4π) ≤ 0.311²`
(`traceRho_sq_div_le`). Given the enclosure of the ball Gram matrix of the capture vectors this
is the field `hgrad` for the frozen even fields (`gradientNorm_frozenEvenFields_le`).
''', body, NS_TR, opens='open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank\nopen NavierStokes.Nonuniqueness.FiniteRank.EvenSup\nopen NavierStokes.Nonuniqueness.FiniteRank.EvenOp NavierStokes.Nonuniqueness.FiniteRank.EvenMass\nopen SobolevSpace SobolevSpace.GraphSpace NavierStokes.Nonuniqueness.Ball\nopen scoped RealInnerProductSpace', noncomputable=True)

    open(WORK / 'modules.txt', 'w').write('\n'.join(written) + '\n')
    print(len(written), 'modules')


if __name__ == '__main__':
    stages = [a for a in sys.argv[1:] if not a.startswith('--')]
    for a in sys.argv[1:]:
        if a.startswith('--work='):
            WORK = Path(a.split('=', 1)[1])
        if a.startswith('--out='):
            OUTDIR = Path(a.split('=', 1)[1])
    if WORK is None:
        sys.exit(__doc__)
    WORK.mkdir(parents=True, exist_ok=True)
    for s in stages:
        {'grids': grids, 'moments': moments, 'designOp': lambda: design('op'),
         'designTrace': lambda: design('trace'), 'certs': certs, 'lean': lean}[s]()
