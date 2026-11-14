#!/usr/bin/env python3
"""Witnesses of the K6 capture certificate (packed low-rank LDL^T) in exact integers.

Input (OUT, from capture-center.py): the exact center rows {sector}-A.npy on the grid 2^-40, the
scaling exponents and certified energy lower bounds {sector}-tables.json, {sector}-center.json;
and the eigenvector and eigenvalue numerators of Ball/Data/Eigenvectors/grid.json.
Output (OUT): the factor columns, the approximate products V ~ a C~, the low-rank weights, the
K6 weights g_a = floor(K6 sigma_a^2 e_lo,a 2^88), the m x m Gram factors and {sector}-meta.json
with every size and budget (the allowed bilinear bound epsS of the center). Floating point only
proposes; the Lean checks verify everything exactly. Usage: capture-k6.py SECTOR OUT
"""
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np

sector, tabdir = sys.argv[1:3]
outdir = tabdir
N, m = (1257, 19) if sector == 'even' else (1260, 25)
K = Fr(1089, 2500) if sector == 'even' else Fr(1113, 2500)
PI_HI, PI_LO = Fr(31416, 10000), Fr(31415, 10000)
grid = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Ball', 'Data', 'Eigenvectors', 'grid.json')))
cp = int(grid['precision'])
Cnum = [[int(grid['eig_vec_' + sector][k * m + j]) for j in range(m)] for k in range(N)]
cmu = int(grid['precision']) + 12
lam = [4095 * int(x) for x in grid['eig_val_' + sector]]
T_ = json.load(open(f'{tabdir}/{sector}-tables.json'))
C_ = json.load(open(f'{tabdir}/{sector}-center.json'))
q = C_['q']
pexp = T_['p']
sig = np.array([2.0 ** (q - p) for p in pexp])
cg = cp + q
s2elo = [Fr(a, b) for a, b in T_['s2elo']]
sA, tL, tV, tW, sC = 40, 36, 24, 24, 50
P = 2 * tL
assert 2 * tV + tW == P
Aint = np.load(f'{tabdir}/{sector}-A.npy')
At = Aint / 2.0 ** sA
Ct_exact = [[Cnum[k][j] * 2 ** pexp[k] for j in range(m)] for k in range(N)]   # at 2^-cg
Ctf = np.array([[float(x) / 2.0 ** cg for x in row] for row in Ct_exact])
Vint = np.rint((At @ Ctf) * 2.0 ** tV).astype(np.int64)
mu = np.array([x / 2.0 ** cmu for x in lam])
# weights t_j <= 2^tW / (4 pi mu_j):  t_j lam_j 4 PI_HI <= 2^(tW + cp)
tint = [int(Fr(2 ** (tW + cmu), 1) / (4 * PI_HI * x)) for x in lam]
g = [math.floor(K * s2elo[k] * 2 ** P) for k in range(N)]
gf = np.array([float(x) for x in g]) / 2.0 ** P
tf = np.array([float(x) for x in tint]) / 2.0 ** tW
Vf = Vint / 2.0 ** tV
X0 = np.diag(gf) - At + Vf @ np.diag(tf) @ Vf.T
X0 = (X0 + X0.T) / 2
lmin = np.linalg.eigvalsh(X0)[0]
tau = Fr(1, 10000)
rb_bias_real = 2.0 ** -28
b = int(math.ceil((float(tau) + N * rb_bias_real * 1.01) * 2.0 ** P))
L = np.linalg.cholesky(X0 - (b / 2.0 ** P) * np.eye(N))
Lint = np.rint(L * 2.0 ** tL).astype(np.int64)
R = (X0 - (b / 2.0 ** P) * np.eye(N)) - (Lint / 2.0 ** tL) @ (Lint / 2.0 ** tL).T
maxR = float(np.abs(R).max())
assert maxR < rb_bias_real / 100, maxR
print(f'{sector}: lambda_min(X0) {lmin:.4e}  max|R| {maxR:.2e}')
# widths
bA = int(np.abs(Aint).max()).bit_length() + 1
bV = int(np.abs(Vint).max()).bit_length() + 1
bL = int(np.abs(Lint).max()).bit_length() + 1
T = 2 ** max(tint).bit_length()
G = 2 ** max(g).bit_length()
c = 2 ** (P - sA)
alpha = max(c, 2 ** (bV - 1) * T)
mb = int(1.1 * float(np.abs(X0).max()) * 2.0 ** P).bit_length() + 1
rb = int(rb_bias_real * 2.0 ** P).bit_length() + 1      # slotBias rb = 2^(rb-1) = 2^-28 real
w = 0
for ww in range(96, 160):
    entry = 2 ** (mb - 1) + b + N * 2 ** (2 * (bL - 1))
    fit = 2 * (m * 2 ** (bV - 1) * T * 2 ** (bV - 1) + c * 2 ** (bA - 1) + G)
    if 2 * entry < 2 ** ww and fit < 2 ** ww:
        w = ww; break
# V check: rounded C' at 2^-sC
def roundShift(z, s):
    return (z + 2 ** (s - 1)) >> s     # floor division, as Int.ediv by a positive power
Cr = [[roundShift(Ct_exact[l][j], cg - sC) for j in range(m)] for l in range(N)]
BB = 2 ** max(abs(x) for row in Cr for x in row).bit_length()
cv = 2 ** (sA + sC - tV)
alphav = max(BB, cv)
# exact residual of the V check (integers): sum_l Cr_lj A_lk - cv V_kj
Ai = [[int(x) for x in row] for row in Aint.tolist()]
Vi = [[int(x) for x in row] for row in Vint.tolist()]
maxres = 0
Aobj = np.array(Ai, dtype=object); Crobj = np.array(Cr, dtype=object)
prod = Aobj.T.dot(Crobj)                       # (k, j) = sum_l A_lk Cr_lj
for k in range(N):
    for j in range(m):
        maxres = max(maxres, abs(prod[k][j] - cv * Vi[k][j]))
gb = maxres.bit_length() + 2
fitv = 2 * (N * (BB * 2 ** (bA - 1)) + cv * 2 ** (bV - 1))
while fitv >= 2 ** w:
    w += 1
eta = Fr(2 ** (gb - 1), 2 ** (sA + sC)) + N * Fr(2 ** (bA - 1), 2 ** sA) * Fr(1, 2 ** (sC + 1))
# Phi with N m eta^2 <= Phi^2 (Phi rational, rounded up)
Phi = Fr(math.ceil(math.sqrt(N * m) * float(eta) * 1.000001 * 10 ** 15), 10 ** 15)
assert N * m * eta ** 2 <= Phi ** 2
# zeta: Gram of C~ (exact), m x m
def gram_int(X, Y):
    return [[sum(X[k][i] * Y[k][j] for k in range(N)) for j in range(m)] for i in range(m)]
def ldl_witness(Mint, s):
    """Float LDL^T of Mint/2^s minus a fraction of its smallest eigenvalue; integers at 2^-s."""
    A = np.array([[float(Fr(x, 2 ** s)) for x in row] for row in Mint])
    ev = np.linalg.eigvalsh(A)
    assert ev[0] > 0, ev[0]
    Lc = np.linalg.cholesky(A - 0.5 * ev[0] * np.eye(len(A)))
    # A - eps I = Lc Lc^T = L D L^T with unit L: L = Lc / diag, D = diag^2
    dg = np.diag(Lc)
    Lu = Lc / dg[None, :]
    Ls = [[int(round(Lu[i][k] * 2 ** s)) for k in range(len(A))] for i in range(len(A))]
    ds = [int(round(dg[k] ** 2 * 2 ** s)) for k in range(len(A))]
    # exact Gershgorin check (tau = 0)
    n = len(A)
    Rm = [[2 ** (2 * s) * Mint[i][j] - sum(Ls[i][k] * ds[k] * Ls[j][k] for k in range(n))
           for j in range(n)] for i in range(n)]
    ok = all(sum(abs(Rm[i][j]) + abs(Rm[j][i]) for j in range(n) if j != i) <= 2 * Rm[i][i]
             for i in range(n))
    return Ls, ds, ok, ev[0]
Gz = gram_int(Ct_exact, Ct_exact)
lz = max(np.linalg.eigvalsh(np.array([[float(Fr(x, 2 ** (2 * cg))) for x in r] for r in Gz])))
za, zb = int(math.ceil(math.sqrt(lz) * 1.0001 * 10 ** 6)), 10 ** 6
Mz = [[(za ** 2 * 2 ** (2 * cg) if i == j else 0) - zb ** 2 * Gz[i][j] for j in range(m)]
      for i in range(m)]
sz = 2 * cg
Lz, dz, okz, evz = ldl_witness(Mz, sz)
Gk = gram_int(Vi, Vi)
Gkf = np.array([[float(Fr(x, 2 ** (2 * tV))) for x in r] for r in Gk])
mus = np.array([float(Fr(x, 2 ** cmu)) for x in lam])
lk = max(np.linalg.eigvalsh(np.diag(1 / mus) @ Gkf @ np.diag(1 / mus)))
ka, kb = int(math.ceil(math.sqrt(lk) * 1.0001 * 10 ** 6)), 10 ** 6
Mk = [[(ka ** 2 * 2 ** (2 * tV) * lam[i] ** 2 if i == j else 0) - kb ** 2 * 2 ** (2 * cmu) * Gk[i][j]
       for j in range(m)] for i in range(m)]
sk = 2 * cmu + 2 * tV
Lk, dk, okk, evk = ldl_witness(Mk, sk)
assert okz and okk, (okz, okk)
zeta, kappa = Fr(za, zb), Fr(ka, kb)
# budget: eps_S (1 + 2 zeta kappa tau^2) + 2 kappa tau^2 Phi <= tauc, tau^2 = 1/(4 pi) <= 1/(4 PI_LO)
tauc = Fr(b - N * 2 ** (rb - 1), 2 ** P)
t2 = 1 / (4 * PI_LO)
epsS = (tauc - 2 * kappa * t2 * Phi) / (1 + 2 * zeta * kappa * t2)
epsS = Fr(math.floor(float(epsS) * 0.999 * 10 ** 12), 10 ** 12)
print(f'tauc {float(tauc):.4e} zeta {float(zeta):.4f} kappa {float(kappa):.4f} Phi {float(Phi):.2e}'
      f' epsS {float(epsS):.3e} w {w} gb {gb}')
meta = dict(q=q, cg=cg, cmu=cmu, N=N, m=m, sA=sA, tL=tL, tV=tV, tW=tW, sC=sC, P=P, cp=cp, b=b, w=w, bA=bA, bV=bV, bL=bL,
            T=T, G=G, c=c, alpha=alpha, mb=mb, rb=rb, BB=BB, cv=cv, alphav=alphav, gb=gb,
            eta=str(eta), Phi=str(Phi), za=za, zb=zb, ka=ka, kb=kb, sz=sz, sk=sk,
            tauc=str(tauc), epsS=str(epsS), lambda_min=float(lmin), maxR=maxR,
            pmax=max(pexp))
json.dump(meta, open(f'{outdir}/{sector}-meta.json', 'w'), indent=1)
data = {'U': [str(x) for x in Lint.T.ravel()],
        'V': [str(x) for x in Vint.T.ravel()], 't': [str(x) for x in tint],
        'g': [str(x) for x in g], 'p': [str(x) for x in pexp],
        'Lz': [str(x) for r in Lz for x in r], 'dz': [str(x) for x in dz],
        'Lk': [str(x) for r in Lk for x in r], 'dk': [str(x) for x in dk]}
for key, val in data.items():
    json.dump({key: val}, open(f'{outdir}/{sector}-{key}.json', 'w'))
# the compact data files of the Lean modules
import capture_hex
Lt = Lint.T.tolist()
capture_hex.write_rows(f'{outdir}/{sector}-U.hex', Lt, lower=True)
capture_hex.write_rows(f'{outdir}/{sector}-V.hex', Vint.T.tolist())
for key, rows in (('t', [tint]), ('Lz', Lz), ('dz', [dz]), ('Lk', Lk), ('dk', [dk])):
    capture_hex.write_rows(f'{outdir}/{sector}-{key}.hex', rows)
print('written', outdir)
