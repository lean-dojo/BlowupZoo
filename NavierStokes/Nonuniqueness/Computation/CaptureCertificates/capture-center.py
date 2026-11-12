#!/usr/bin/env python3
"""Exact centers and per-mode tables of the capture certificates.

Pipeline (from the repository root, after `lake build`): capture-dump.py OUT; for each SECTOR in
even, odd: capture-center.py SECTOR OUT, capture-k6.py SECTOR OUT, capture-eps4.py SECTOR OUT,
then capture-lean-center.py, capture-lean-assembly.py, capture-lean-k6.py SECTOR OUT . 50 3,
capture-lean-eps4.py SECTOR OUT . 2 and capture-lean-eps3.py SECTOR OUT . 2.

This step decodes the certified pairing entries E_ab of evenQEntry / oddQEntry from the dump
exactly as the tile reads `tileEntryBiased` define them, the squared-norm bounds and root
intervals, and computes: the Jacobi scalings sigma_a = 2^(q - p_a), the frame scale numerators
r_a (rho^ = r / 2^62, within relative 2^-50 of 2 or 2 sqrt(alpha)), the multipliers
m_a = r_a 2^(P - p_a), the diagonal mass shifts dg_a ~ 2^40 delta_Q sigma_a^2 M_aa with their
half-width T, the center rows round(m_a m_b E_ab / 2^K) + [a = b] dg_a on the grid 2^-40 and the
bilinear bound of sigma A_delta sigma minus the center (the envelopes of the entry errors and
the uniform rounding terms). Usage: capture-center.py SECTOR OUT
"""
# Exact center and per-mode tables of the capture certificates from the certified pairing
# entries (Lean dump) and the certified mass enclosures. Writes OUT/{sector}-center.npz and
# OUT/{sector}-center.json.
import json, math, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext
import numpy as np
getcontext().prec = 80
sector, out = sys.argv[1:3]
dump, massf = f'{out}/{sector}-dump.txt', f'{out}/{sector}-mass.txt'
N, G = (1257, 96) if sector == 'even' else (1260, 95)
R, ETA = 62, 50
# --- decode the tile dump exactly as tileEntryBiased / evenQEntry
lit, S, W, loc, modes = {}, {}, {}, {}, []
def big(h):
    v = 0
    for i, c in enumerate(h.split(':')):
        v |= int(c, 16) << (4096 * i)
    return v
for line in open(dump):
    p = line.split()
    if p[0] == 'T':
        n = int(p[1]); S[n] = int(p[2]); W[n] = int(p[3]); lit[n] = big(p[7])
    elif p[0] == 'L':
        loc[(int(p[1]), int(p[2]))] = (int(p[3]), int(p[4]), int(p[5]))
    else:
        modes.append([int(x) for x in p[1:]])
modes.sort()
grp = [x[1] for x in modes]; kind = [x[2] for x in modes]; deg = [x[3] for x in modes]
col = [x[4] for x in modes]; num = [x[5] for x in modes]; mag = [x[6] for x in modes]
amp = [x[7] for x in modes]
slot = lambda w, i, x: (x >> (w * i)) & ((1 << w) - 1)
blocks = {}
Eb = [[0] * N for _ in range(N)]
for a in range(N):
    for b in range(N):
        n, pos, sw = loc[(grp[a], grp[b])]
        if (n, pos) not in blocks:
            blocks[(n, pos)] = slot(W[n], pos, lit[n])
        qq = col[a] + S[n] * col[b] if sw == 0 else col[b] + S[n] * col[a]
        Eb[a][b] = slot(64, 3 + qq, blocks[(n, pos)])
E = [[x - 2 ** 63 for x in row] for row in Eb]
# --- masses (grid 2^-40); e_z (odd index 0): 4 pi 32^3 / 3 with the 20-digit pi bounds
mlo, mhi = [0] * N, [0] * N
for line in open(massf):
    a, lo, hi = map(int, line.split())
    mlo[a], mhi[a] = lo, hi
PI_LO, PI_HI = Fr(314159265358979323846, 10 ** 20), Fr(314159265358979323847, 10 ** 20)
if sector == 'odd':
    mlo[0] = math.floor(4 * PI_LO * 32 ** 3 / 3 * 2 ** 40)
    mhi[0] = math.ceil(4 * PI_HI * 32 ** 3 / 3 * 2 ** 40)
ez = (lambda a: sector == 'odd' and a == 0)
# root bounds alpha in [(n-1), (n+1)] / 2^64 (e_z: alpha = 0)
def alo(a): return Fr(0) if ez(a) else Fr(num[a] - 1, 2 ** 64)
def ahi(a): return Fr(0) if ez(a) else Fr(num[a] + 1, 2 ** 64)
eta2 = Fr(1, 200)
elo = [((alo(a) / 32) ** 2 + eta2) * Fr(mlo[a], 2 ** 40) for a in range(N)]
ehi = [((ahi(a) / 32) ** 2 + eta2) * Fr(mhi[a], 2 ** 40) for a in range(N)]
ef = [float(x) for x in elo]
p0 = [int(round(0.5 * math.log2(x))) for x in ef]
q = max(0, -min(p0))
p = [x + q for x in p0]
PM = max(p)
sig2 = [Fr(2 ** (2 * q), 2 ** (2 * p[a])) for a in range(N)]
# --- frame scales rho^ = r / 2^R
def isqrt_round(x):  # nearest integer to sqrt(x) for an integer x
    s = math.isqrt(x)
    return s + 1 if (s + 1) ** 2 - x < x - s ** 2 else s
r = []
for a in range(N):
    if ez(a):
        r.append(int((Decimal(2) * Decimal('3.14159265358979323846264338327950288')).sqrt() * (Decimal(2) ** R) + Decimal('0.5')))
    elif kind[a] == 0:
        r.append(2 ** (R + 1))
    else:
        r.append(isqrt_round(4 * num[a] * 2 ** (2 * R - 64)))
def rho_ok(a):
    if ez(a):
        lo2, hi2 = 2 * PI_LO, 2 * PI_HI
    elif kind[a] == 0:
        return r[a] == 2 ** (R + 1)
    else:
        lo2, hi2 = Fr(4 * (num[a] - 1), 2 ** 64), Fr(4 * (num[a] + 1), 2 ** 64)
    return (Fr(r[a] * (2 ** ETA - 1), 2 ** (R + ETA))) ** 2 <= lo2 and hi2 <= (Fr(r[a] * (2 ** ETA + 1), 2 ** (R + ETA))) ** 2
assert all(rho_ok(a) for a in range(N))
m = [r[a] * 2 ** (PM - p[a]) for a in range(N)]
K0 = 2 * PM + 2 * R - 5 - 2 * q
assert K0 >= 1
# --- diagonal mass shift dg = delta sigma^2 M on 2^-40, with half-width Td
delta = Fr(1, 5000)
dg, td = [], 0
for a in range(N):
    lo_, hi_ = delta * sig2[a] * Fr(mlo[a], 2 ** 40), delta * sig2[a] * Fr(mhi[a], 2 ** 40)
    d = round((lo_ + hi_) / 2 * 2 ** 40)
    dg.append(d)
    td = max(td, math.ceil(max(Fr(d, 2 ** 40) - lo_, hi_ - Fr(d, 2 ** 40)) * 2 ** 40))
Td = td + 1
# --- center integers: round(m_a m_b E_ab / 2^K0) + [a = b] dg_a
half = 2 ** (K0 - 1)
A = [[((m[a] * m[b] * E[a][b] + half) >> K0) + (dg[a] if a == b else 0) for b in range(N)]
     for a in range(N)]
assert all(A[a][b] == A[b][a] for a in range(N) for b in range(a))
Amax = max(abs(x) for row in A for x in row)
Dmax = max(abs(x) for x in dg)
# --- bilinear bound of sigma A_delta sigma - center
epsA = Fr(3072 * 900, 2 ** 48); epsR = Fr(1, 2 ** 44)
WB = 36893488147419103232 if sector == 'even' else None
WB = 2 ** 65
epsN = (Fr(WB, 2 ** 48) + Fr(3072 * 900, 2 ** 48)) / 2 ** 48
epsB = epsN / 2 ** 48 + Fr(1, 2 ** 36)
S0 = sum(x * x for x in m)
S1 = sum(m[a] ** 2 * mag[a] ** 2 for a in range(N))
S2 = sum(m[a] ** 2 * amp[a] ** 2 for a in range(N))
fac = (1 + Fr(1, 2 ** ETA)) ** 2 * Fr(2 ** (2 * q), 2 ** (2 * PM + 2 * R))
B0, B1, B2 = fac * S0, fac * S1 / 2 ** 96, fac * S2 / 2 ** 40
def ratsqrt_up(x, digits=12):
    v = Fr(math.ceil(math.sqrt(float(x)) * (1 + 1e-12) * 10 ** digits), 10 ** digits)
    while v * v < x:
        v += Fr(1, 10 ** digits)
    return v
X0, X1, X2 = ratsqrt_up(B0), ratsqrt_up(B1), ratsqrt_up(B2)
bA = Amax.bit_length() + 1
Gam = Fr(2 ** (bA - 1) + Dmax, 2 ** 40) + Fr(1, 2 ** 41)
tau, eta, s2, taud = Fr(1, 2 ** 41), Fr(1, 2 ** ETA), 1296, Fr(Td, 2 ** 40)
assert N <= s2
parts = dict(A=epsA * X1 ** 2, R=epsR * X2 ** 2, N=2 * epsN * X1 * X0, B=epsB * X0 ** 2,
             U=(tau + eta * (2 + eta) * Gam) * s2, D=taud)
epsS = sum(parts.values())
print(sector, 'q', q, 'PM', PM, 'K0', K0, 'Amax bits', Amax.bit_length(), 'Td', Td,
      'epsS %.4e' % float(epsS), {k: '%.2e' % float(v) for k, v in parts.items()})
# energies for the K6 / E4 generators: sigma^2 e in [s2elo, s2ehi]
s2elo = [sig2[a] * elo[a] for a in range(N)]
s2ehi = [sig2[a] * ehi[a] for a in range(N)]
meta = dict(sector=sector, N=N, R=R, eta=ETA, q=q, PM=PM, K0=K0, Td=Td, bA=bA, Dmax=Dmax,
            S0=S0, S1=S1, S2=S2, X0=str(X0), X1=str(X1), X2=str(X2), Gam=str(Gam),
            epsS=str(epsS), epsS_float=float(epsS),
            parts={k: float(v) for k, v in parts.items()},
            relw_max=max(float(Fr(mhi[a] - mlo[a], mlo[a])) for a in range(N)))
json.dump(meta, open(f'{out}/{sector}-center.json', 'w'), indent=1)
json.dump(dict(p=p, r=r, m=m, dg=dg, mlo=mlo, mhi=mhi, num=num, kind=kind, deg=deg, mag=mag,
               amp=amp, grp=grp, col=col,
               s2elo=[[x.numerator, x.denominator] for x in s2elo],
               s2ehi=[[x.numerator, x.denominator] for x in s2ehi]),
          open(f'{out}/{sector}-tables.json', 'w'))
np.save(f'{out}/{sector}-A.npy', np.array(A, dtype=np.int64))
print('written')
