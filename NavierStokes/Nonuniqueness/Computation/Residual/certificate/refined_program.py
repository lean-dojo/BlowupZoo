# generator of Profile/RefinedResidualProgram.lean: stored bounds and the row check of the refined candidate
import sys, glob
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
B = BOUNDS + '/'
def roundup(n, bits=40):
    if n == 0: return (0, 0)
    k = max(n.bit_length() - bits, 0)
    return (-(-n // 2**k), k)
rows = {}
for f in glob.glob(B + 'rows*.txt'):
    for line in open(f):
        j, v = line.split(); rows[int(j)] = int(v)
assert sorted(rows) == list(range(2407)), len(rows)
norms = {}
for line in open(B + 'norms.txt'):
    t, v, d = line.split(); norms[int(t)] = (int(v), int(d))
rowB = [roundup(rows[j]) for j in range(2407)]
nuB = [roundup(norms[t][0], 30) for t in range(26)]
dB = [roundup(norms[t][1], 30) for t in range(26)]
def lit(ck): c, k = ck; return f"Nat.shiftLeft {c} {k}" if k else f"{c}"
def block(items, var, ind='    '):
    lines = []; cur = ind + '['
    for i, x in enumerate(items):
        last = i == len(items) - 1
        piece = x + ('] ' + var + ' 0' if last else ',')
        if len(cur) + 1 + len(piece) > 100:
            lines.append(cur); cur = ind + ' ' + piece
        else:
            cur = cur + (' ' if not cur.endswith('[') else '') + piece
    lines.append(cur)
    return '\n'.join(lines)
C = 100
def tree(name, lo, hi, ind):
    if hi - lo == 1: return f"{name}{lo} j"
    mid = (lo + hi) // 2
    return (f"cond (Nat.blt j {mid * C})\n{ind}  ({tree(name, lo, mid, ind + '  ')})\n"
            f"{ind}  ({tree(name, mid, hi, ind + '  ')})")
o = ["""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.RefinedResidualCandidate
public import NavierStokes.Nonuniqueness.Profile.ResidualChain
public import NavierStokes.Nonuniqueness.Profile.ResidualFactorNormSums
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals

/-!
# The residual program of the refined candidate

The row check of the residual program at the `2407` nodes in `β` of the refined candidate
(`refinedResidualRowCheck`), with its stored row bounds (`refinedRowBound`), and the stored
bounds of the norm numerators of the factor tables (`refinedNormBound`, `refinedDeltaBound`).
The bounds are the program's own values computed with compiled code and rounded up to `40`
(rows) and `30` (norms) significant bits; the certificates check them in the kernel.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics
"""]
nch = (2407 + C - 1) // C
for k in range(nch):
    items = [lit(rowB[j]) for j in range(k * C, min((k + 1) * C, 2407))]
    o.append(f"""/-- The stored row bounds of the rows `{k * C}` to `{min((k + 1) * C, 2407) - 1}`. -/
def refinedRowBound{k} (j : ℕ) : ℕ :=
  List.getD
{block(items, f'(j - {k * C})')}
""")
o.append(f"""/-- The stored bound of the weighted squared residual of the row `j`. -/
def refinedRowBound (j : ℕ) : ℕ :=
  {tree('refinedRowBound', 0, nch, '  ')}

/-- The row check of the residual program of the refined candidate at the `β` node `j`. -/
def refinedResidualRowCheck (j : ℕ) : Bool :=
  residualRowCheck 352 (betaWord 2406 trigTableLiteral2406 1 1 j)
    (betaWord 2406 trigTableLiteral2406 0 1 j) (thetaNodeSin 1) (thetaNodeCos 1)
    (residualFactorRow 2406 1200 trigTableLiteral2406 refinedRadialRow refinedPolarRow
      refinedSwirlRow refinedPressureRow j) (refinedRowBound j)

/-- The stored bounds of the norm numerators of the factor tables of the refined rows. -/
def refinedNormBound (t : ℕ) : ℕ :=
  List.getD
{block([lit(x) for x in nuB], 't')}

/-- The stored bounds of the products of the weight sums of the factors. -/
def refinedDeltaBound (t : ℕ) : ℕ :=
  List.getD
{block([lit(x) for x in dB], 't')}

end NavierStokes.SpectralProfile
""")
open(sys.argv[1], 'w').write('\n'.join(o))
# constants for the energy module
open(B + 'consts.py', 'w').write(f"rowB={rowB!r}\nnuB={nuB!r}\ndB={dB!r}\n")
