#!/usr/bin/env python3
"""Witnesses of the eps4 capture certificate (residual bound, Loewner form).

Reads the K6 data of capture-k6.py and the certified energy weights sigma^2 e in
[s2elo, s2ehi] of capture-center.py (OUT), chooses el = floor(2^40 sigma^2 e_lo), the rounded
midpoints eh with the half-width EN / 2^60, forms the integer residual R = V 2^(R - tV) - eh Ct Ln
and the Gram matrices G_E, H_R exactly, the certificate matrix
c (eps^2 Lambda G_E Lambda - (1 + theta) H_R - nu Lambda^2) and its dense LDL^T witness, and writes
OUT/{sector}-e4num.json for capture-lean-eps4.py. Usage: capture-eps4.py SECTOR OUT
"""
import json, math, os, sys
from fractions import Fraction as Fr
import numpy as np

sector, tabdir = sys.argv[1:3]
datadir = tabdir
S = sector.capitalize()
M = json.load(open(f'{datadir}/{sector}-meta.json'))
Lj = json.load(open(f'{datadir}/{sector}-lean.json')) if os.path.exists(f'{datadir}/{sector}-lean.json') else {}
N, m, w, tV, cp, q, cg = M['N'], M['m'], M['w'], M['tV'], M['cp'], M['q'], M['cg']
cmu = M['cmu']
HERE = os.path.dirname(os.path.abspath(__file__))
grid = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'Ball', 'Data', 'Eigenvectors', 'grid.json')))
Cnum = [[int(grid['eig_vec_' + sector][k * m + j]) for j in range(m)] for k in range(N)]
Ln = [4095 * int(x) for x in grid['eig_val_' + sector]]
pexp = [int(x) for x in json.load(open(f'{datadir}/{sector}-p.json'))['p']]
Vflat = [int(x) for x in json.load(open(f'{datadir}/{sector}-V.json'))['V']]
Vt = [[Vflat[j * N + k] for j in range(m)] for k in range(N)]
Ct = [[Cnum[k][j] * 2 ** pexp[k] for j in range(m)] for k in range(N)]
T_ = json.load(open(f'{tabdir}/{sector}-tables.json'))
s2elo = [Fr(a, b) for a, b in T_['s2elo']]
s2ehi = [Fr(a, b) for a, b in T_['s2ehi']]
sl = si = se = 40
el = [math.floor(x * 2 ** sl) for x in s2elo]
ei = [-((-2 ** (sl + si)) // x) for x in el]                 # ceil(2^(sl+si) / el)
eh = [round((lo + hi) / 2 * 2 ** se) for lo, hi in zip(s2elo, s2ehi)]
epse = max(max(hi - Fr(h, 2 ** se), Fr(h, 2 ** se) - lo) for lo, hi, h in zip(s2elo, s2ehi, eh))
EN = math.ceil(epse * 2 ** 60) + 1
epse = Fr(EN, 2 ** 60)
assert all(hi <= Fr(h, 2 ** se) + epse and Fr(h, 2 ** se) - epse <= lo for lo, hi, h in zip(s2elo, s2ehi, eh))
emax = Fr(max(ei), 2 ** si)
R = se + cg + cmu
sh = R - tV
Rint = [[Vt[k][j] * 2 ** sh - eh[k] * Ct[k][j] * Ln[j] for j in range(m)] for k in range(N)]
GE = [[sum(el[k] * Ct[k][i] * Ct[k][j] for k in range(N)) for j in range(m)] for i in range(m)]
HR = [[sum(ei[k] * Rint[k][i] * Rint[k][j] for k in range(N)) for j in range(m)] for i in range(m)]
epsn, epsd = (3, 200) if sector == 'even' else (29, 2000)
thn, thd = 1, 2
mulo = Fr(44, 100) if sector == 'even' else Fr(46, 100)
zeta = Fr(M['za'], M['zb'])
epsS, Phi = Fr(M['epsS']), Fr(M['Phi'])
theta = Fr(thn, thd)
nu = (1 + 1 / theta) * emax * (epsS * zeta / mulo + Phi / mulo + epse * zeta) ** 2
nu = Fr(math.ceil(float(nu) * 1.001 * 10 ** 15), 10 ** 15)
nun, nud = nu.numerator, nu.denominator
a = epsn ** 2 * thd * nud * 2 ** (si + 2 * R)
b = epsd ** 2 * (thd + thn) * nud * 2 ** (2 * cmu + sl + 2 * cg)
dd = epsd ** 2 * thd * nun * 2 ** (sl + 2 * cg + si + 2 * R)
Mx = [[a * Ln[i] * GE[i][j] * Ln[j] - b * HR[i][j] - (dd * Ln[i] ** 2 if i == j else 0)
       for j in range(m)] for i in range(m)]
s = max(abs(x) for r in Mx for x in r).bit_length() // 2 + 4
A = np.array([[float(Fr(x, 2 ** (2 * s))) for x in r] for r in Mx])
ev = np.linalg.eigvalsh(A)
print(f'{sector}: eps4 certificate min eig (scaled) {ev[0]:.3e} max {ev[-1]:.3e}, nu {float(nu):.2e}')
assert ev[0] > 0
# integer factor of A' = Mx / 2^s scaled to O(1): ldltCheck reads A = M / 2^s
s2 = 2 * s
Lc = np.linalg.cholesky(A - 0.5 * ev[0] * np.eye(m))
dg = np.diag(Lc)
Lu = Lc / dg[None, :]
# ldltCheck(M, L, d, s): A = M / 2^s with L / 2^s, d / 2^s; here M is Mx and A = Mx / 2^s2
Ls = [[round(Fr(float(Lu[i][k])) * 2 ** s2) for k in range(m)] for i in range(m)]
ds = [round(Fr(float(dg[k] ** 2)) * 2 ** s2) for k in range(m)]
Rm = [[2 ** (2 * s2) * Mx[i][j] - sum(Ls[i][k] * ds[k] * Ls[j][k] for k in range(m))
       for j in range(m)] for i in range(m)]
assert all(sum(abs(Rm[i][j]) + abs(Rm[j][i]) for j in range(m) if j != i) <= 2 * Rm[i][i]
           for i in range(m)), 'dense check fails'
print('epse', float(epse), 'emax', float(emax))
json.dump(dict(el=el, ei=ei, eh=eh, EN=EN, L4=[x for r in Ls for x in r], d4=ds, s2=s2, nun=nun, nud=nud,
               epsn=epsn, epsd=epsd, thn=thn, thd=thd, maxei=max(ei), emax=str(emax), nu=str(nu),
               sl=sl, si=si, se=se, GE=None),
          open(f'{datadir}/{sector}-e4num.json', 'w'))
