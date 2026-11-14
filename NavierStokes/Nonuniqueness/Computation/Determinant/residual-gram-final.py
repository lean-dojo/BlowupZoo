#!/usr/bin/env python3
"""Exact per-pair data of the final residual Gram enclosure of the stored odd fields
(Determinant/ResidualGramFinalData): the parameters t, t' of the Cauchy-Schwarz splits, the a
priori bounds of the diagonal split forms and the entry errors, chosen so that the rational checks
of `Shifted.ResidualCertificate` hold for the zero family (`Shifted.Zero.residualCertificate_checked`;
verified here in exact arithmetic, with the same formula as `residualGramErrQ`).

Inputs (exported from Lean with `#eval`, one line each, space separated; R = Shifted.Zero):
  CENTERS: `Shifted.gramCenter R.residualGrams a b` for b < 25, a <= b (pair order
           b(b+1)/2 + a); `Shifted.defCenter R.residualGrams a`; `Shifted.defAbsHi R.residualGrams a`;
  ROWS:    `Shifted.resErrRow R.residualRowBudgets (t / 3) (t % 3)` for t < 75;
           `Shifted.resErrY R.residualRowBudgets (t / 2) (t % 2)` for t < 50.
Usage: residual-gram-final.py CENTERS ROWS [--write]; without --write the module on disk is
compared with the generated text.
"""
import math, sys
from fractions import Fraction as F
from pathlib import Path
L = open(sys.argv[1]).read().split('\n')
cent = list(map(int, L[0].split())); dc = list(map(int, L[1].split())); dab = list(map(int, L[2].split()))
R = open(sys.argv[2]).read().split('\n')
erow = list(map(int, R[0].split())); ey_ = list(map(int, R[1].split()))
assert len(cent) == 325 and len(erow) == 75 and len(ey_) == 50
idx = lambda a, b: b * (b + 1) // 2 + a
rad = 2 ** 31; drad = 2 ** 31
etaQ = F(2 * 10 ** 6) * F(613, 2 ** 41) / 612
piHi = F(314159265358979323847, 10 ** 20)
def errQ(Ga, Gb, Ka, Kb, Da, Db, Pa, Pb, ex, ey, t, tp):
    S = piHi / 2 * (ex + F(101, 100) * ey) ** 2
    SY = piHi / 2 * ey ** 2
    dR = F(4, 10 ** 8)
    return (etaQ / 2 * (Ga + Gb)
            + (t * (3 * S) + (Kb - Db + 3 * S) / t + (tp * dR * 3 * SY + (Pb + dR * 3 * SY) / tp)) / 2
            + (t * (3 * S) + (Ka - Da + 3 * S) / t + (tp * dR * 3 * SY + (Pa + dR * 3 * SY) / tp)) / 2
            + 2 * (3 * S + dR * 3 * SY))
KaQ = lambda a: F(cent[idx(a, a)] + rad, 2 ** 80)
DaQ = lambda a: F(dc[a] - drad, 2 ** 80)
PaQ = lambda a: F(dab[a], 2 ** 80)
rowMax = lambda c: max(erow[3 * c], erow[3 * c + 1], erow[3 * c + 2])
yMax = lambda c: max(ey_[2 * c], ey_[2 * c + 1])
exQ = lambda a, b: F(max(rowMax(a), rowMax(b)), 2 ** 80)
eyQ = lambda a, b: F(max(yMax(a), yMax(b)), 2 ** 80)
TS = 2 ** 24
def params(a, b):
    ex, ey = exQ(a, b), eyQ(a, b)
    S = float(piHi) / 2 * float(ex + F(101, 100) * ey) ** 2
    SY = float(piHi) / 2 * float(ey) ** 2
    Qa = float(KaQ(a) - DaQ(a)) + 3 * S; Qb = float(KaQ(b) - DaQ(b)) + 3 * S
    Pa = float(PaQ(a)); Pb = float(PaQ(b))
    t = math.sqrt((Qa + Qb) / 2 / (3 * S)); tp = math.sqrt((Pa + Pb) / 2 / (4e-8 * 3 * SY))
    return max(1, round(t * TS)), max(1, round(tp * TS))
GS = 2 ** 120
tL = [0] * 325; tpL = [0] * 325; eL = [0] * 325; gL = [0] * 25
for a in range(25):
    tn, tpn = params(a, a); tL[idx(a, a)] = tn; tpL[idx(a, a)] = tpn
    t, tp = F(tn, TS), F(tpn, TS)
    rhs = KaQ(a) + errQ(0, 0, KaQ(a), KaQ(a), DaQ(a), DaQ(a), PaQ(a), PaQ(a), exQ(a, a), eyQ(a, a), t, tp)
    g = rhs / (1 - etaQ)
    gL[a] = math.ceil(g * GS * (1 + F(1, 10 ** 9))) + 1
    assert rhs <= (1 - etaQ) * F(gL[a], GS)
for b in range(25):
    for a in range(b + 1):
        if a != b:
            tn, tpn = params(a, b); tL[idx(a, b)] = tn; tpL[idx(a, b)] = tpn
        t, tp = F(tL[idx(a, b)], TS), F(tpL[idx(a, b)], TS)
        e = errQ(F(gL[a], GS), F(gL[b], GS), KaQ(a), KaQ(b), DaQ(a), DaQ(b), PaQ(a), PaQ(b),
                 exQ(a, b), eyQ(a, b), t, tp)
        eL[idx(a, b)] = math.ceil(e * GS * (1 + F(1, 10 ** 9))) + 1
        assert e <= F(eL[idx(a, b)], GS)
def wrap(xs, ind='  '):
    out = []; line = ind
    for i, x in enumerate(xs):
        s = str(x) + (', ' if i < len(xs) - 1 else '')
        if len(line) + len(s) > 99:
            out.append(line.rstrip()); line = ind
        line += s
    out.append(line.rstrip())
    return '\n'.join(out)
mod = f'''/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/
module

public import Mathlib.Data.Nat.Basic

/-!
# The parameters of the final residual Gram enclosure

For every pair `a ≤ b < 25` (slot `b(b+1)/2 + a`): the parameters `t`, `t'` of the
Cauchy-Schwarz splits at the scale `2^24` (`resFinalT`, `resFinalTp`) and the entry error
(`resFinalErr`) at `2^120`; for every field the a priori bound of the diagonal split form
(`resFinalDiag`) at `2^120`. Written by `Computation/Determinant/residual-gram-final.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The parameters `t` of the pairs at the scale `2^24`. -/
def resFinalT : List ℕ := [
{wrap(tL, '  ')}]

/-- The parameters `t'` of the pairs at the scale `2^24`. -/
def resFinalTp : List ℕ := [
{wrap(tpL, '  ')}]

/-- The a priori bounds of the diagonal split forms at the scale `2^120`. -/
def resFinalDiag : List ℕ := [
{wrap(gL, '  ')}]

/-- The entry errors of the pairs at the scale `2^120`. -/
def resFinalErr : List ℕ := [
{wrap(eL, '  ')}]

end NavierStokes.Nonuniqueness.Determinant
'''
out = Path(__file__).resolve().parent.parent.parent / 'Determinant' / 'ResidualGramFinalData.lean'
if '--write' in sys.argv:
    out.write_text(mod)
else:
    print('agrees' if out.read_text() == mod else 'DIFFERS')
