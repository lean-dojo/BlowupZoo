# generator of Profile/RefinedResidualEnergy.lean: δ, node bounds, the energy bound and the targets
import sys, re
from fractions import Fraction as F
import math
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
sys.path.insert(0, BOUNDS)
from consts import rowB, nuB, dB
import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def shift(t): return 600 if t < 15 else 0
def eta(t): return F(1203, 2**120) if 8 <= t < 15 else F(1, 2**120)
nu = [F(c * 2**k, 2**(120 + shift(t))) for t, (c, k) in enumerate(nuB)]
nd = [eta(t) * F(c * 2**k, 2**shift(t)) for t, (c, k) in enumerate(dB)]
def err(v):
    if v < 4: return F(1, 2**62)
    t = v - 4
    return nu[t] * (F(2, 2**62) + F(1, 2**124)) + nd[t] + F(1, 2**156)
def bnd(v):
    if v < 4: return 1 + F(1, 2**62)
    t = v - 4
    return nu[t] + nd[t] + err(v)
def dec_up(x, sig=3):
    if x == 0: return (0, 0)
    k = 0
    while x * F(10)**k < 10**(sig - 1): k += 1
    while x * F(10)**k >= 10**sig: k -= 1
    y = x * F(10)**k
    a = -(-y.numerator // y.denominator)
    return (a, k)
def val(ak): a, k = ak; return F(a) * F(10)**(-k)
def frac(ak):
    a, k = ak
    if k > 0: return f"{a} / 10 ^ {k}"
    if k == 0: return f"{a}"
    return f"{a * 10**(-k)}"
Xd = [dec_up(bnd(v)) for v in range(30)]; Ed = [dec_up(err(v)) for v in range(30)]
XX = [val(x) for x in Xd]; EE = [val(x) for x in Ed]
src = open(os.path.join(REPO, 'NavierStokes/Nonuniqueness/Profile/ResidualNodeFormula.lean')).read()
mons = []
for c in range(3):
    body = src[src.index(f'def residualMonomials{c} : List PairMonomial :='):]
    body = body[body.index('['):body.index(']\n') + 1]
    mons.append([(int(m.group(2)), [int(x) for x in m.group(3).split(',')])
                 for m in re.finditer(r'⟨(true|false), (\d+), \[([\d, ]*)\]⟩', body)])
def prod(l):
    p = F(1)
    for x in l: p *= x
    return p
pe = [sum(co * (prod(XX[v] + EE[v] for v in vs) - prod(XX[v] for v in vs)) for co, vs in mons[c]) for c in range(3)]
dmax = max(pe) / 968
dd = dec_up(dmax, 2)
delta = val(dd)
def h(N, j): return 1 if j in (0, N) else 2
S = sum(h(2406, j) * c * 2**k for j, (c, k) in enumerate(rowB))
Kc = 612 * 2**100 * (968 * 2**674)**2
Q = F(3141593 * S, 4000000 * 2406 * Kc)
qf = math.sqrt(Q.numerator / Q.denominator)
qd = dec_up(F(qf) * (1 + F(1, 10**7)), 6)
q = val(qd)
while q * q < Q:
    qd = (qd[0] + 1, qd[1]); q = val(qd)
E = F(4 * 3141593, 1000000) * (q + delta * F(2171, 1000))**2
target = F(49, 266200000000000000)
print("delta", float(delta), "Q", float(Q), "q", float(q), "E", float(E), "target", float(target),
      "ok", E <= target, file=sys.stderr)
assert E <= target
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
Sdig = str(S)
Slines = [Sdig[i:i + 90] for i in range(0, len(Sdig), 90)]
text = f"""/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualRows
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms0
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms1
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms2
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms3
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms4
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms5
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms6
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms7
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualNorms8
public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedResidualDeltas
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable2406
public import NavierStokes.Nonuniqueness.Profile.ResidualNodes
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.Profile.RefinedResidualProgram

/-!
# The residual energy of the refined candidate

The residual certificate applied to the refined candidate with `M = 1200`, `N = 2406` nodes
intervals in `β` and `612` in `θ`: the checked data rows, the `2407` row checks, the norm
bounds of the factor tables, the decimal node bounds `refinedNodeBound` and errors
`refinedNodeErr`, the perturbation bound `δ = {float(delta):.2g}` and the final inequality give
the compactified residual energy at most `ε_U² / 22³` with `ε_U = 7 / 5000000`
(`refinedCandidate_compactifiedResidualEnergy_le`), hence the Euclidean bound of the frozen
stationary residual (`SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert`) and its
pairing with zero-boundary fields (`abs_integral_inner_frozenStationaryResidual_le`). The
certified energy is `{float(E):.4g}` against `{float(target):.4g}`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis CAS.Numerics CompactifiedTrig

/-- The trapezoid sum of the stored row bounds. -/
def refinedRowBoundTotal : ℕ :=
  {(chr(92) + chr(10) + '    ').join(Slines) if False else Slines[0]}"""
# a long numeral cannot be split, so write it as a sum of chunks times powers of ten
parts = []
rest = S; e = 0; chunks = []
while rest:
    chunks.append((rest % 10**80, e)); rest //= 10**80; e += 80
expr = ' +\n    '.join(f"{c} * 10 ^ {e}" if e else f"{c}" for c, e in reversed(chunks))
text = text[:text.rindex('def refinedRowBoundTotal : ℕ :=')] + f"""def refinedRowBoundTotal : ℕ :=
  {expr}

{_doc('The doubled trapezoid sum of all 2407 residual row bounds is at most the stored total, with weight one at the endpoints and two in the interior.')}theorem refinedRowBound_sum :
    natSum (2406 + 1) (fun j ↦ trapezoidDouble 2406 j * refinedRowBound j) ≤
      refinedRowBoundTotal := by
  cega [fast]

/-- The norm bounds of the factor tables of the refined rows. -/
noncomputable def refinedν (t : ℕ) : ℝ :=
  (refinedNormBound t : ℝ) / 2 ^ (120 + residualNormShift t)

/-- The norm bounds of the factor tables of the changes: radial, swirl and pressure within
`2 ^ -120`, polar within `1203 · 2 ^ -120`. -/
noncomputable def refinedνΔ (t : ℕ) : ℝ :=
  residualNormEta (1 / 2 ^ 120) ((1200 + 3) / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) t *
    (refinedDeltaBound t : ℝ) / 2 ^ residualNormShift t

/-- Decimal bounds of the node variables. -/
def refinedNodeBound (v : ℕ) : ℚ :=
  List.getD
{block([frac(x) for x in Xd], 'v')}

/-- Decimal bounds of the node errors. -/
def refinedNodeErr (v : ℕ) : ℚ :=
  List.getD
{block([frac(x) for x in Ed], 'v')}

{_doc('Every refined factor norm budget is nonnegative.')}theorem refinedν_nonneg (t : ℕ) : 0 ≤ refinedν t := by unfold refinedν; positivity

{_doc('Every refined coefficient-perturbation norm budget is nonnegative.')}theorem refinedνΔ_nonneg (t : ℕ) : 0 ≤ refinedνΔ t := by
  unfold refinedνΔ residualNormEta
  split_ifs <;> positivity

set_option exponentiation.threshold 1024 in
{_doc('Each of the 30 propagated residual-node magnitude bounds is at most its stored decimal budget.')}theorem refinedChainBound_le {{v : ℕ}} (hv : v < 30) :
    chainBound refinedν refinedνΔ v ≤ refinedNodeBound v := by
  interval_cases v <;>
    norm_num [chainBound, chainErr, refinedν, refinedνΔ, refinedNormBound, refinedDeltaBound,
      residualNormShift, residualNormEta, refinedNodeBound, Nat.shiftLeft_eq]

set_option exponentiation.threshold 1024 in
{_doc('Each of the 30 propagated residual-node error bounds is at most its stored decimal budget.')}theorem refinedChainErr_le {{v : ℕ}} (hv : v < 30) :
    chainErr refinedν refinedνΔ v ≤ refinedNodeErr v := by
  interval_cases v <;>
    norm_num [chainErr, refinedν, refinedνΔ, refinedNormBound, refinedDeltaBound,
      residualNormShift, residualNormEta, refinedNodeErr, Nat.shiftLeft_eq]

{_doc('Each residual component has polynomial perturbation error at most `968 * 14/10^14` under the refined node budgets.')}theorem refinedPairPolyErr_le (c : Fin 3) :
    pairPolyErr (residualMonomials c) (chainBound refinedν refinedνΔ)
      (chainErr refinedν refinedνΔ) ≤
      968 * ({frac(dd)}) := by
  refine (pairPolyErr_mono (residualMonomials c) (X' := fun v ↦ (refinedNodeBound v : ℝ))
    (e' := fun v ↦ (refinedNodeErr v : ℝ))
    (fun _ _ v _ ↦ chainBound_nonneg refinedν_nonneg refinedνΔ_nonneg v)
    (fun _ _ v _ ↦ chainErr_nonneg refinedν_nonneg refinedνΔ_nonneg v)
    (fun μ hμ v hv ↦ refinedChainBound_le (residualMonomials_vars_lt c μ hμ v hv))
    (fun μ hμ v hv ↦ refinedChainErr_le (residualMonomials_vars_lt c μ hμ v hv))).trans ?_
  fin_cases c <;>
    norm_num [pairPolyErr, prodErr, residualMonomials, residualMonomials0, residualMonomials1,
      residualMonomials2, refinedNodeBound, refinedNodeErr]

set_option exponentiation.threshold 2000 in
/-- **The residual energy of the refined candidate.** -/
theorem refinedCandidate_compactifiedResidualEnergy_le :
    refinedCandidate.compactifiedResidualEnergy ≤
      ENNReal.ofReal (Nonuniqueness.Frozen.residualEnergyBound : ℝ) := by
  have hν : ∀ t < 26, (residualFactorTable (rowArray 1200 refinedRadialRow)
      (rowArray (1200 + 1) refinedPolarRow) (rowArray 1200 refinedSwirlRow)
      (rowArray 1200 refinedPressureRow) t).2.2.l1Norm ≤ refinedν t := fun t ht ↦
    (l1Norm_residualFactorTable_le ht).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast forall_of_rangeAll (show RangeAll _ 0 (12 + 14) from rangeAll_append
        (rangeAll_append (rangeAll_append refinedNormBounds_range0 refinedNormBounds_range1)
          (rangeAll_append refinedNormBounds_range2 refinedNormBounds_range3))
        (rangeAll_append (rangeAll_append refinedNormBounds_range4 refinedNormBounds_range5)
          (rangeAll_append refinedNormBounds_range6
            (rangeAll_append refinedNormBounds_range7 refinedNormBounds_range8)))) ⟨t, ht⟩)
      (by positivity))
  have hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin 1200 → Fin 150 → ℚ)
      (ΔP : Fin (1200 + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (∀ m l, |(ΔP m l : ℝ)| ≤ ((1200 : ℕ) + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ refinedνΔ t := by
    intro t ht ΔR ΔS ΔA ΔP hR hP hS hA
    refine (l1Norm_residualFactorTable_delta_le hR (by simpa using hP) hS hA ht).trans ?_
    have hη : 0 ≤ residualNormEta (1 / 2 ^ 120) ((1200 + 3) / 2 ^ 120) (1 / 2 ^ 120)
        (1 / 2 ^ 120) t := by
      unfold residualNormEta
      split_ifs <;> positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast forall_of_rangeAll refinedDeltaBounds_check ⟨t, ht⟩) hη) (by positivity)
  refine compactifiedResidualEnergy_le_of_residualRowChecks refinedCandidate refinedCandidate_scale
    (N := 2406) (lit := trigTableLiteral2406) (by norm_num) (words := trigTableWords2406)
    trigTableWords2406_eq_ofPacked trigTableWords2406_eq (by norm_num) (by norm_num)
    packedRows_refinedRadialRow packedRows_refinedPolarRow packedRows_refinedSwirlRow
    packedRows_refinedPressureRow (aR := fun m l ↦ publishedCoefficient refinedRadialWords m l)
    (aS := fun m l ↦ publishedCoefficient refinedSwirlWords m l)
    (aP := fun m l ↦ publishedCoefficient refinedPressureWords m l) rfl rfl rfl
    abs_refinedRadial_sub_rowArray_le abs_refinedSwirl_sub_rowArray_le
    abs_refinedPressure_sub_rowArray_le refinedPolarRows_stencil refinedν refinedνΔ hν hΔ
    (δ := {frac(dd)}) (by norm_num) refinedPairPolyErr_le refinedRowBound
    (fun j hj ↦ refinedResidualRows_check ⟨j, by omega⟩) refinedRowBound_sum le_rfl ?_
  refine (residualEnergy_final_le (q := {frac(qd)}) (by norm_num) ?_ (by norm_num)).trans ?_
  · have hnat : 3141593 * refinedRowBoundTotal * (10 ^ {qd[1]}) ^ 2 ≤
        {qd[0]} ^ 2 * (4000000 * 2406 * (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) := by
      decide +kernel
    rw [div_le_iff₀ (by positivity), div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  · norm_num [Nonuniqueness.Frozen.residualEnergyBound, Nonuniqueness.Frozen.epsU]

end NavierStokes.SpectralProfile

namespace NavierStokes

open Nonuniqueness MeasureTheory

/-- **The frozen stationary residual is small in the Euclidean volume.** -/
theorem SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert :
    (∫⁻ x, ENNReal.ofReal (‖frozenStationaryResidual x‖ ^ 2)) ≤
      ENNReal.ofReal ((Frozen.epsU : ℝ) ^ 2) :=
  lintegral_sq_frozenStationaryResidual_le_of_energy (by
    rw [frozenCandidate_eq]
    exact SpectralProfile.refinedCandidate_compactifiedResidualEnergy_le)

end NavierStokes

namespace NavierStokes.Nonuniqueness

open MeasureTheory SobolevSpace.GraphSpace
open scoped ENNReal Sobolev InnerProductSpace

/-- The pairing of the frozen stationary residual with zero-boundary fields on a bounded open
set. -/
theorem abs_integral_inner_frozenStationaryResidual_le {{Ω : Set (ℝ^3)}}
    (v : H¹₀(Ω; ℝ^3)) :
    |∫ x in Ω, ⟪frozenStationaryResidual x,
        (ZeroBoundaryVectorSpace.toLp v : ℝ^3 → ℝ^3) x⟫_ℝ| ≤
      (Frozen.epsU : ℝ) * ‖ZeroBoundaryVectorSpace.toLp v‖ :=
  abs_integral_inner_frozenStationaryResidual_le_of_lintegral
    SpectralProfile.lintegral_sq_frozenStationaryResidual_le_cert v

end NavierStokes.Nonuniqueness
"""
open(sys.argv[1], 'w').write(text)
