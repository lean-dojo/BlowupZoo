#!/usr/bin/env python3
"""Exact per-field data of the even residual energy bounds (EvenResidual/GramFinalData): the
parameters t, t' of the Cauchy-Schwarz splits and the a priori bounds of the split forms of the
19 even fields, chosen so that the rational check of EvenResidual/GramFinal holds (verified here
in exact arithmetic, with the same formula as `residualGramErrQ`).

Input (exported from Lean with `#eval`, one line each, space separated):
  `evGramCenter a`, `evDefCenter a`, `evDefAbsHi a` for a < 19 (EvenResidual/GramEnclosure);
  `evErrRow (t / 3) (t % 3)` for t < 57 and `evErrY (t / 2) (t % 2)` for t < 38
  (EvenResidual/RowBudgetNumbers).
Usage: even-gram-final.py INPUT [--write]; without --write the module on disk is compared with
the generated text.
"""
import math
import sys
from fractions import Fraction as F
from pathlib import Path

L = open(sys.argv[1]).read().split('\n')
cent, dc, dab, erow, ey_ = (list(map(int, L[i].split())) for i in range(5))
assert len(cent) == len(dc) == len(dab) == 19 and len(erow) == 57 and len(ey_) == 38
rad = 2 ** 31
etaQ = F(2 * 10 ** 6) * F(613, 2 ** 41) / 612
piHi = F(314159265358979323847, 10 ** 20)
dR = F(4, 10 ** 8)


def errQ(K, D, P, ex, ey, t, tp):
    S = piHi / 2 * (ex + F(101, 100) * ey) ** 2
    SY = piHi / 2 * ey ** 2
    half = t * (3 * S) + (K - D + 3 * S) / t + (tp * dR * 3 * SY + (P + dR * 3 * SY) / tp)
    return half / 2 + half / 2 + 2 * (3 * S + dR * 3 * SY)


TS = 2 ** 24
GS = 2 ** 120
tL, tpL, gL = [], [], []
for a in range(19):
    K = F(cent[a] + rad, 2 ** 80)
    D = F(dc[a] - rad, 2 ** 80)
    P = F(dab[a], 2 ** 80)
    ex = F(max(erow[3 * a: 3 * a + 3]), 2 ** 80)
    ey = F(max(ey_[2 * a: 2 * a + 2]), 2 ** 80)
    S = float(piHi) / 2 * float(ex + F(101, 100) * ey) ** 2
    SY = float(piHi) / 2 * float(ey) ** 2
    t = math.sqrt((float(K - D) + 3 * S) / (3 * S))
    tp = math.sqrt((float(P) + 4e-8 * 3 * SY) / (4e-8 * 3 * SY))
    tn, tpn = max(1, round(t * TS)), max(1, round(tp * TS))
    rhs = K + errQ(K, D, P, ex, ey, F(tn, TS), F(tpn, TS))
    g = math.ceil(rhs / (1 - etaQ) * GS * (1 + F(1, 10 ** 9))) + 1
    assert rhs <= (1 - etaQ) * F(g, GS)
    tL.append(tn)
    tpL.append(tpn)
    gL.append(g)


def wrap(xs, ind='  '):
    out = []
    line = ind
    for i, x in enumerate(xs):
        s = str(x) + (', ' if i < len(xs) - 1 else '')
        if len(line) + len(s) > 99:
            out.append(line.rstrip())
            line = ind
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
# The parameters of the even residual energy bounds

For every even field `a < 19`: the parameters `t`, `t'` of the Cauchy-Schwarz splits at the scale
`2^24` (`evFinalTList`, `evFinalTpList`) and the a priori bound of its split form at the scale
`2^120` (`evFinalDiag`). Written by `Computation/EvenResidual/even-gram-final.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

/-- The parameters `t` of the fields at the scale `2^24`. -/
def evFinalTList : List ℕ := [
{wrap(tL)}]

/-- The parameters `t'` of the fields at the scale `2^24`. -/
def evFinalTpList : List ℕ := [
{wrap(tpL)}]

/-- The a priori bounds of the split forms at the scale `2^120`. -/
def evFinalDiag : List ℕ := [
{wrap(gL)}]

end NavierStokes.Nonuniqueness.EvenResidual
'''
out = Path(__file__).resolve().parent.parent.parent / 'EvenResidual' / 'GramFinalData.lean'
if '--write' in sys.argv:
    out.write_text(mod)
else:
    print('match' if out.exists() and out.read_text() == mod else 'DIFFERS')
for a in range(19):
    print(a, float(F(gL[a], GS)), float(F(cent[a], 2 ** 80)), tL[a] / TS, tpL[a] / TS)
print('sum', sum(float(F(g, GS)) for g in gL) * 22 ** 3)
