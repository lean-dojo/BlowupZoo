/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientRule
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGramSplit
public import NavierStokes.Nonuniqueness.Exact.Candidates.EigenpairRegularity
public import NavierStokes.Nonuniqueness.Exact.OddFields.ColumnSums
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.AngularEigenfunction
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Candidate
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.LinearizedResidual
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Lines

/-!
# The gradient pairing of two stored odd fields splits by columns

## Motivation

The test of (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a
matrix above the Gram matrix `D i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the 25 stored
odd inverse fields. The rule of `Candidates/OddGradientRule.lean` is on the full period in `β`,
with weights of both signs, because the first spherical column of a stored field is a cosine
series in `β` and the later columns are sine series. For the mass the two parts do not meet
(`Candidates/OddGramSplit.lean`). Do they meet in the gradient pairing?

## The idea

No. In the spherical frame the nine entries of the derivative of an axisymmetric field
`(V_r, V_θ, V_φ)` are `∂_r V_i` in the radial column, `(∂_θ V_r - V_θ)/r`, `(∂_θ V_θ + V_r)/r`,
`∂_θ V_φ / r` in the polar column and `-V_φ/r`, `-V_φ cot θ / r`, `(V_r + V_θ cot θ)/r` in the
azimuthal column. The first column of a stored field is `f(r) cos θ e_r + g(r) sin θ e_θ`, with
no swirl. So four of its entries vanish, and the other five are, at a fixed radius, multiples
of `cos θ`, `sin θ`, `sin θ`, `cos θ`, `cos θ`: the entries `(θ,θ)` and `(φ,φ)` are the same
multiple of `cos θ`, since `(sin θ)' = cos θ` and `sin θ cot θ = cos θ`.

The later part is a sum over the columns `l ≥ 1` of radial factors times the zonal harmonic
`S_l` of degree `2l+1` and `T_l = -S_l'`, plus a swirl. Its entries `(r,r)`, `(θ,r)`, `(r,θ)`
are combinations of the `S_l`, of the `T_l` and of the `T_l`. The sum of its entries `(θ,θ)`
and `(φ,φ)` contains `T_l' + cot θ T_l`, which is `(2l+1)(2l+2) S_l` by the Legendre equation,
so it is a combination of the `S_l`. The swirl of the later part meets only entries of the
first column that vanish. Hence, at every radius, the sum of the nine products is `cos θ`
times a combination of the `S_l`, `l ≥ 1`, plus `sin θ` times a combination of the `T_l`,
`l ≥ 1`. Since `cos θ = S_0` and `sin θ = T_0`, its integral against `sin θ` over `[0, π/2]`
is zero by the two orthogonalities of `OddGramSplit.lean`. In the compactified variables the
integral over `ℝ³` is the integral of these `θ`-integrals, so the cross term vanishes.

## Main results

* `CompactifiedTrig.eval_weightedGradient_col_zero` (scope: all real tables, all `β`, `θ`, target
  degrees at least `(Mβ + 3, Mθ + 1)`): the three entries of the radial column.
  `Supported.eval_weightedGradient_zero_one`, `Supported.eval_weightedGradient_one_one`,
  `Supported.eval_weightedGradient_two_two_mul_sin` (all supported real tables, the same `β`,
  `θ` and degrees): the entries `(r,θ)`, `(θ,θ)` and `sin θ` times `(φ,φ)`. Six entries in all,
  through the values of the tables and of their derivatives.
* `FiniteRank.OddCoefficients.exists_eval_weightedGradientTrig_of_axial` (all odd fields of
  level 8 whose tables are `ρ(β) cos θ`, `σ(β) sin θ`, `0`, all `β`, all `θ` with
  `sin θ ≠ 0`): the nine weighted derivative tables in closed form.
* `Eigenpair.cos_mul_polarAngularBasis_add_sin_mul_deriv` (all `L`, all columns, all `θ`): the
  Legendre equation of the polar basis.
* `Eigenpair.integral_cos_mul_scalar_add_sin_mul_polar_mul_sin` (all `L`, all coefficients
  that vanish on the column `0`): `cos θ` and `sin θ` are orthogonal to the later columns.
* `Eigenpair.CandidateCoefficients.laterWeightedGradientTrig` (a definition, scope: all stored
  odd fields): the nine weighted derivative tables of the later columns and of the swirl.
  `weightedGradientTrig_eq_add` (all stored odd fields): the tables of the field are those of
  the first column plus these; no module uses this statement.
* `decayingFieldBounds_laterVelocity`, `inner_frame_fderiv_laterVelocity_weighted` (all stored
  odd fields of positive scale; the second at all points with `β ∈ (0, π/2)`, `θ ∈ (0, π)`):
  the later part is a decaying field, and the weighted frame matrix of its derivative is the
  value of these tables.
* `laterWeightedGradientTrig_parityAtβ_zero`, `laterWeightedGradientTrig_parityAtβ_pi_div_two`,
  `laterWeightedGradientTrig_parityAtθ_zero`, `laterWeightedGradientTrig_parityAtθ_pi_div_two`
  (all stored odd fields, all nine entries): the tables are odd about `β = 0` and `β = π/2` and
  have level 8's gradient parities in `θ`.
* `differentiableAt_columnValue`, `eval_laterVelocityTrig_zero_eq_sum`,
  `eval_laterVelocityTrig_one_eq_sum` (all stored odd fields, all `β`, `θ`): the column sums are
  differentiable, and the radial and the polar table of the later part are sums over the
  columns.
* `exists_eval_firstColumn_velocityTrig`, `exists_eval_laterWeightedGradientTrig` (all stored
  odd fields; the second for every `β`): the tables of the first column are `ρ(β) cos θ`,
  `σ(β) sin θ`, `0`, and four combinations of the tables of the later part are sums over the
  columns `l ≥ 1`.
* `Eigenpair.CandidateCoefficients.integral_sum_firstColumn_weightedGradientTrig_mul_later_mul_sin`
  (all pairs of stored odd fields, every `β`): the `θ`-integral of the nine products is zero.
* `weighted_sum_inner_fderiv_firstColumn_laterVelocity_point`,
  `integral_sum_inner_fderiv_firstColumn_laterVelocity` (all pairs of stored odd fields of one
  positive scale; the first at all points with `β ∈ (0, π/2)`, `θ ∈ (0, π)`): the weighted
  Frobenius product of the two derivatives is the sum of the nine products of the tables, and
  `∫ ∑_k ⟨∂_k v₀, ∂_k v₁'⟩ = 0`.
* `fderiv_cartesianVelocity_eq_add` (all stored odd fields, all points but the origin): the
  derivative of the field is the derivative of the first column plus that of the later part.
* `PDE.CoordinateSystems.Spherical.weighted_sum_inner_apply_single_eq_of_frame` (all pairs of
  continuous linear maps of `ℝ³`, all pairs of real weights),
  `integral_sum_inner_fderiv_eq_nodes_of_tables` (all pairs of fields with weighted derivative
  tables of equal parities, all `s > 0`, all `N`, `P` with `Mβ < 2N`, `0 < P`, `Mθ ≤ P`): the
  Frobenius product through the frame matrices, and the gradient pairing as a sum over the
  nodes of `[0, π/2]²`.
* `Eigenpair.CandidateCoefficients.integral_sum_inner_fderiv_pair_eq_add`,
  `integral_sum_inner_fderiv_laterVelocity_eq_nodes`,
  `integral_sum_inner_fderiv_firstColumn_eq_nodes`, `integral_sum_inner_fderiv_pair_eq_nodes`
  (all pairs of stored odd fields of one positive scale; the rules for all `N`, `P` with
  `2M + 6 < 2N`, `2L + 1 ≤ P`): the pairing is the pairing of the first columns plus the
  pairing of the later parts, each a node sum with the weights `quarterTrapezoidWeight N`,
  `quarterSinWeight P`.
* `partWeightedGradientTrig`, `partGradientNodeValue` (definitions, scope: all stored odd
  fields, all `N`, `P`): the eighteen weighted derivative tables of the two parts and their
  values at the nodes. `sum_partWeightedGradientTrig_mul` (all pairs of stored odd fields, all
  `β`, `θ`): the sum over the eighteen tables of the products is the sum over the nine entries
  of the products of the first columns plus those of the later parts.
* `integral_sum_inner_fderiv_eq_nodeGramOf` (all families of stored odd fields of one positive
  scale, the same `N`, `P`): the Gram matrix of the gradients is `4π s³` times the node Gram
  matrix of the eighteen weighted derivative tables.

## Relations

The integrand is written as in `integral_sum_inner_fderiv_pair_eq_periodRule`
(`Candidates/OddGradientRule.lean`), with `fderiv` on `EuclideanSpace.single k 1`. The entries
of the first column are level 8's `OddCoefficients.eval_weightedGradientTrig_col_zero`,
`_zero_one`, `_zero_two`, `_one_one`, `_two_one`, `_one_two`, `_two_two`
(`Profile/FiniteRank/Odd/NodeFormulas.lean`), with `firstScalarAngularBasis`,
`firstPolarAngularBasis` (`Profile/Eigenpair/Candidate.lean`) and
`eval_firstColumn_velocityTrig_zero`, `_one` (`Exact/OddFields/NodeFormulas.lean`). The later
part uses `eval_part_velocityTrig` (`Exact/OddFields/ColumnSums.lean`),
`OddCoefficients.eval_dβ_of_eq_sum`, `eval_dθ_of_eq_sum` (`Profile/FiniteRank/Odd/RowForms.lean`),
`TrigPoly2.eval_dθ_mul_sin_β` (PDEAtlas), `hasDerivAt_angularFlux`
(`Profile/Eigenpair/AngularEigenfunction.lean`) and
`integral_meridional_pairing_eq_zero` (`Candidates/OddGramSplit.lean`). The derivatives on a
line are `TrigPoly2.eval_dβ_eq_of_eval_eq_mul`, `eval_dθ_eq_of_eval_eq_mul`,
`eval_dβ_eq_zero_of_const`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2Lines.lean`, staged) and
level 8's `CompactifiedTrig.eval_dθ_eq_zero_of_const` (`Profile/CompactifiedTrigOrigin.lean`).
The Legendre equation of the polar basis is the degree `2l + 1` of PDEAtlas's
`sin_mul_deriv_zonalHarmonicDeriv_add`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalCalculus.lean`, staged). The integral
over `ℝ³` is `PDE.CoordinateSystems.Spherical.integral_eq_quadrant_of_compactified` with
`sum_inner_apply_single_eq_sum_inner_frame`, level 8's
`OddCoefficients.inner_frame_fderiv_weighted` and `CompactifiedTrig.inner_frame_fderiv_field`.
Integrability is `DecayingFieldBounds.add`, `const_smul` (`Candidates/EigenpairRegularity.lean`)
and `memLp_two_fderiv_apply` (`Candidates/OddGram.lean`). The rules are
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_rule` (PDEAtlas) with the parities of level 8's
tables (`OddCoefficients.weightedGradientTrig_parityAtβ_zero`, `_parityAtβ_pi_div_two`,
`_parityAtθ_zero`, `_parityAtθ_pi_div_two`, `Profile/FiniteRank/Odd/WeightedParity.lean`) and of
the weighted gradient of supported tables (`Supported.weightedGradient_parityAtβ_zero`,
`_parityAtβ_pi_div_two`, `_parityAtθ_zero`, `Exact/Trial/WeightedGradient.lean`;
`weightedGradient_parityAtθ_pi_div_two_of_odd`, `Candidates/OddGradientRule.lean`). The first
columns are even about `β = 0` and the later parts are odd there, which is why the pairing of
the whole fields needs the rule on the full period
(`integral_sum_inner_fderiv_pair_eq_periodRule`) or this split. The mass twins are
`integral_inner_cartesianVelocity_pair_eq_add`, `integral_inner_cartesianVelocity_pair_eq_nodes`
and `integral_inner_cartesianVelocity_eq_nodeGramOf` (`Candidates/OddGramSplit.lean`).
`Exact/OddFields/GradientColumnSums.lean`,
`GradientAngularGram.lean` and `GradientRowForm.lean` use this module: the tables
`partWeightedGradientTrig`, `cos_mul_polarAngularBasis_add_sin_mul_deriv`,
`integral_sum_inner_fderiv_pair_eq_nodes` and `sum_partWeightedGradientTrig_mul`.

## What stays open

Nothing is enclosed here, and no program evaluates the eighteen weighted derivative tables at
the nodes. The tables are sums over the columns (`partGradientColumnForms`,
`Exact/OddFields/GradientColumnSums.lean`), the sum over the nodes in `θ` is taken in closed
form (`integral_sum_inner_fderiv_eq_rowForm`, `Exact/OddFields/GradientRowForm.lean`), and the
kernel programs of the gradient rows bound the resulting row form from above
(`Exact/OddFields/GradientFinal.lean`). The closed forms of the
tables of the first column are also in `ExactCert/EigenResidual/ExactVars.lean`, which a module
of `Exact/` does not import. The statements take two fields of one scale; the cross term
vanishes for any two scales, and the proof here works in one compactified variable.
`weighted_sum_inner_fderiv_point` (`Candidates/OddGradientRule.lean`) keeps its own proof; it is
a case of `weighted_sum_inner_apply_single_eq_of_frame` with the two weights
`sin β / cos² β`, and no Lean statement links the two. Level 8's rule
`OddCoefficients.integral_gradient_cartesianVelocity_eq_nodes` has the right side of
`integral_sum_inner_fderiv_firstColumn_eq_nodes` and the integrand written with
`PDE.partialDeriv`; no theorem links the two integrands.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ}

/-! ### Six entries of the weighted derivative table -/

/-- **The radial column of the weighted derivative table**: for all real tables, all `β`, `θ`
and target degrees `Nβ ≥ Mβ + 3`, `Nθ ≥ Mθ + 1`, the entry `(i, 0)` is
`s⁻¹ sin β (cos β ∂_β U_i - sin β U_i)`. No support condition is needed. The proof evaluates the
table; it is the proof of level 8's `OddCoefficients.eval_weightedGradientTrig_col_zero`. -/
theorem eval_weightedGradient_col_zero (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (β θ : ℝ)
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (i : Fin 3) :
    (weightedGradient s U i 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * (Real.sin β *
      (Real.cos β * (U i).dβ.eval β θ - Real.sin β * (U i).eval β θ)) := by
  fin_cases i <;>
    simp only [weightedGradient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp (disch := omega) only [eval_smul, eval_sub, eval_resize, eval_mul, eval_sinβ, eval_cosβ,
      Algebra.algebraMap_self, RingHom.id_apply]

namespace Supported

variable {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The entry `(r, θ)` of the weighted derivative table** of supported tables is
`s⁻¹ (∂_θ U_0 - U_1)`, at all `β`, `θ`, for target degrees `Nβ ≥ Mβ + 3`, `Nθ ≥ Mθ + 1`: the
factor `sin β` cancels the two quotients by `sin β`. -/
theorem eval_weightedGradient_zero_one (hU : Supported U) (s β θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 0 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s * ((U 0).dθ.eval β θ - (U 1).eval β θ) := by
  have hW : (weightedGradient s U 0 1 : TrigPoly2 Nβ Nθ ℝ) = (1 / s) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul ((divSinβ (U 0)).dθ - divSinβ (U 1))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, eval_sub,
    ← eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 0) β θ, ← hU.eval_divSinβ_mul_sin 1 β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The entry `(θ, θ)` of the weighted derivative table** of supported tables is
`s⁻¹ (∂_θ U_1 + U_0)`, at all `β`, `θ`, for target degrees `Nβ ≥ Mβ + 3`, `Nθ ≥ Mθ + 1`. The
proof is that of the entry `(r, θ)`. -/
theorem eval_weightedGradient_one_one (hU : Supported U) (s β θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 1 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s * ((U 1).dθ.eval β θ + (U 0).eval β θ) := by
  have hW : (weightedGradient s U 1 1 : TrigPoly2 Nβ Nθ ℝ) = (1 / s) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul ((divSinβ (U 1)).dθ + divSinβ (U 0))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ, eval_add,
    ← eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 1) β θ, ← hU.eval_divSinβ_mul_sin 0 β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The entry `(φ, φ)` of the weighted derivative table** of supported tables, times
`sin θ`, is `s⁻¹ (sin θ U_0 + cos θ U_1)`, at all `β`, `θ`, for target degrees `Nβ ≥ Mβ + 3`,
`Nθ ≥ Mθ + 1`: no division by `sin θ` is left. -/
theorem eval_weightedGradient_two_two_mul_sin (hU : Supported U) (s β θ : ℝ)
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 2 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ * Real.sin θ =
      1 / s * (Real.sin θ * (U 0).eval β θ + Real.cos θ * (U 1).eval β θ) := by
  have hW : (weightedGradient s U 2 2 : TrigPoly2 Nβ Nθ ℝ) = (1 / s) •
      (((sinβ : TrigPoly2 1 0 ℝ).mul (divSinβ (U 0))).resize +
        ((sinβ : TrigPoly2 1 0 ℝ).mul
          ((cosθ : TrigPoly2 0 1 ℝ).mul (polarDivSinβθ U))).resize) := rfl
  rw [hW, eval_smul, eval_add, eval_resize (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_mul, eval_mul, eval_sinβ, eval_cosθ,
    ← hU.eval_divSinβ_mul_sin 0 β θ, ← hU.eval_divSinβ_mul_sin 1 β θ,
    ← hU.eval_polarDivSinβθ_mul_sin β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

end Supported

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile.CompactifiedTrig (eval_dθ_eq_zero_of_const)

variable {M L : ℕ} (F : OddCoefficients M L)

/-! ### The weighted derivative tables of a field of the first spherical degree -/

/-- **The weighted derivative tables of an odd field of the first spherical degree in closed
form.** Let the tables of the field be `U_0 = ρ(β) cos θ`, `U_1 = σ(β) sin θ`, `U_2 = 0`. Then
for every `β` there are numbers `a`, `b`, `e` such that, for every `θ` with `sin θ ≠ 0`, the
entries `(r,r)`, `(θ,r)`, `(r,θ)`, `(θ,θ)`, `(φ,φ)` are `a cos θ`, `b sin θ`, `-e sin θ`,
`e cos θ`, `e cos θ`, and the four entries that contain the swirl are zero. The `β`-derivatives
of the tables are `ρ' cos θ` and `σ' sin θ` because a derivative on a line is unique; the rest
is level 8's formulas for the nine entries. -/
theorem exists_eval_weightedGradientTrig_of_axial {ρ σ : ℝ → ℝ}
    (h0 : ∀ β θ, (F.velocityTrig 0).eval β θ = ρ β * Real.cos θ)
    (h1 : ∀ β θ, (F.velocityTrig 1).eval β θ = σ β * Real.sin θ)
    (h2 : ∀ β θ, (F.velocityTrig 2).eval β θ = 0) (β : ℝ) :
    ∃ a b e : ℝ, ∀ θ : ℝ, Real.sin θ ≠ 0 →
      (F.weightedGradientTrig 0 0).eval β θ = a * Real.cos θ ∧
      (F.weightedGradientTrig 1 0).eval β θ = b * Real.sin θ ∧
      (F.weightedGradientTrig 0 1).eval β θ = -(e * Real.sin θ) ∧
      (F.weightedGradientTrig 1 1).eval β θ = e * Real.cos θ ∧
      (F.weightedGradientTrig 2 2).eval β θ = e * Real.cos θ ∧
      (F.weightedGradientTrig 0 2).eval β θ = 0 ∧
      (F.weightedGradientTrig 1 2).eval β θ = 0 ∧
      (F.weightedGradientTrig 2 0).eval β θ = 0 ∧
      (F.weightedGradientTrig 2 1).eval β θ = 0 := by
  have hρ : HasDerivAt ρ ((F.velocityTrig 0).dβ.eval β 0) β := by
    have hd := hasDerivAt_eval_β (F.velocityTrig 0) β 0
    rwa [show (fun t ↦ (F.velocityTrig 0).eval t 0) = ρ from
      funext fun t ↦ by rw [h0, Real.cos_zero, mul_one]] at hd
  have hσ : HasDerivAt σ ((F.velocityTrig 1).dβ.eval β (Real.pi / 2)) β := by
    have hd := hasDerivAt_eval_β (F.velocityTrig 1) β (Real.pi / 2)
    rwa [show (fun t ↦ (F.velocityTrig 1).eval t (Real.pi / 2)) = σ from
      funext fun t ↦ by rw [h1, Real.sin_pi_div_two, mul_one]] at hd
  have d0 : ∀ θ, (F.velocityTrig 0).dβ.eval β θ =
      (F.velocityTrig 0).dβ.eval β 0 * Real.cos θ :=
    fun θ ↦ eval_dβ_eq_of_eval_eq_mul (fun b ↦ h0 b θ) hρ
  have d1 : ∀ θ, (F.velocityTrig 1).dβ.eval β θ =
      (F.velocityTrig 1).dβ.eval β (Real.pi / 2) * Real.sin θ :=
    fun θ ↦ eval_dβ_eq_of_eval_eq_mul (fun b ↦ h1 b θ) hσ
  have d2 : ∀ θ, (F.velocityTrig 2).dβ.eval β θ = 0 :=
    fun θ ↦ eval_dβ_eq_zero_of_const (fun b ↦ h2 b θ) β
  have t0 : ∀ θ, (F.velocityTrig 0).dθ.eval β θ = ρ β * -Real.sin θ :=
    fun θ ↦ eval_dθ_eq_of_eval_eq_mul (fun t ↦ h0 β t) (Real.hasDerivAt_cos θ)
  have t1 : ∀ θ, (F.velocityTrig 1).dθ.eval β θ = σ β * Real.cos θ :=
    fun θ ↦ eval_dθ_eq_of_eval_eq_mul (fun t ↦ h1 β t) (Real.hasDerivAt_sin θ)
  have t2 : ∀ θ, (F.velocityTrig 2).dθ.eval β θ = 0 :=
    fun θ ↦ eval_dθ_eq_zero_of_const (fun t ↦ h2 β t) θ
  refine ⟨1 / F.scale * (Real.sin β *
      (Real.cos β * (F.velocityTrig 0).dβ.eval β 0 - Real.sin β * ρ β)),
    1 / F.scale * (Real.sin β *
      (Real.cos β * (F.velocityTrig 1).dβ.eval β (Real.pi / 2) - Real.sin β * σ β)),
    1 / F.scale * (ρ β + σ β), fun θ hθ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [F.eval_weightedGradientTrig_col_zero β θ 0, d0 θ, h0 β θ]
    ring
  · rw [F.eval_weightedGradientTrig_col_zero β θ 1, d1 θ, h1 β θ]
    ring
  · rw [F.eval_weightedGradientTrig_zero_one β θ, t0 θ, h1 β θ]
    ring
  · rw [F.eval_weightedGradientTrig_one_one β θ, t1 θ, h0 β θ]
    ring
  · rw [F.eval_weightedGradientTrig_two_two β θ hθ, h0 β θ, h1 β θ, ← mul_assoc (Real.cos θ),
      mul_div_cancel_right₀ _ hθ]
    ring
  · rw [F.eval_weightedGradientTrig_zero_two β θ, h2 β θ, mul_zero]
  · rw [F.eval_weightedGradientTrig_one_two β θ hθ, h2 β θ, mul_zero, zero_div, mul_zero]
  · rw [F.eval_weightedGradientTrig_col_zero β θ 2, d2 θ, h2 β θ]
    ring
  · rw [F.eval_weightedGradientTrig_two_one β θ, t2 θ, mul_zero]

end NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

namespace NavierStokes.SpectralProfile.Eigenpair

open MeasureTheory Finset

/-! ### The angular equation and the orthogonality to the axial profile -/

/-- **The Legendre equation of the polar angular basis**, for every `L`, every column and every
`θ`: `cos θ T_l + sin θ T_l' = (2l+1)(2l+2) sin θ S_l`. Both sides are the derivative of
`sin θ T_l` (`hasDerivAt_angularFlux`), and a derivative is unique. For all degrees the equation
is PDEAtlas's `sin_mul_deriv_zonalHarmonicDeriv_add` (`ZonalCalculus`, staged); this is its
degree `2l + 1` with `T_l = -S_{2l+1}'`. -/
theorem cos_mul_polarAngularBasis_add_sin_mul_deriv (L : ℕ) (l : Fin L) (θ : ℝ) :
    Real.cos θ * polarAngularBasis L l θ + Real.sin θ * deriv (polarAngularBasis L l) θ =
      angularEigenvalue l * Real.sin θ * scalarAngularBasis L l θ := by
  have h1 : HasDerivAt (fun t ↦ Real.sin t * polarAngularBasis L l t)
      (Real.cos θ * polarAngularBasis L l θ + Real.sin θ * deriv (polarAngularBasis L l) θ) θ :=
    (Real.hasDerivAt_sin θ).mul (hasDerivAt_polarAngularBasis L l θ).differentiableAt.hasDerivAt
  exact h1.unique (hasDerivAt_angularFlux L l θ)

/-- **`cos θ` and `sin θ` are orthogonal to the later columns on `[0, π/2]`.** For
coefficients `v`, `w` that vanish on the column `0`,
`∫₀^{π/2} (cos θ ∑ v_l S_l + sin θ ∑ w_l T_l) sin θ dθ = 0`. For `L > 0` the functions `cos θ`
and `sin θ` are the scalar and the polar basis function of the column `0`, and the statement
is `integral_meridional_pairing_eq_zero`; for `L = 0` the sums are empty. -/
theorem integral_cos_mul_scalar_add_sin_mul_polar_mul_sin {L : ℕ} {v w : Fin L → ℝ}
    (hv : ∀ l : Fin L, l.val = 0 → v l = 0) (hw : ∀ l : Fin L, l.val = 0 → w l = 0) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.cos θ * (∑ l : Fin L, v l * scalarAngularBasis L l θ) +
        Real.sin θ * (∑ l : Fin L, w l * polarAngularBasis L l θ)) * Real.sin θ = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · obtain ⟨l0, hl0⟩ : ∃ l0 : Fin L, l0.val = 0 := ⟨⟨0, hL⟩, rfl⟩
    have hS : ∀ θ : ℝ, ∑ l : Fin L, (if l = l0 then (1 : ℝ) else 0) * scalarAngularBasis L l θ =
        Real.cos θ := fun θ ↦ by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      exact firstScalarAngularBasis l0 hl0 θ
    have hT : ∀ θ : ℝ, ∑ l : Fin L, (if l = l0 then (1 : ℝ) else 0) * polarAngularBasis L l θ =
        Real.sin θ := fun θ ↦ by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      exact firstPolarAngularBasis l0 hl0 θ
    have h := integral_meridional_pairing_eq_zero (L := L)
      (a := fun l ↦ if l = l0 then (1 : ℝ) else 0) (a' := v)
      (p := fun l ↦ if l = l0 then (1 : ℝ) else 0) (p' := w)
      (fun l ↦ by
        by_cases hl : l = l0
        · rw [ite_eq_left hl, one_mul]
          exact hv l (by rw [hl]; exact hl0)
        · rw [ite_eq_right hl, zero_mul])
      (fun l ↦ by
        by_cases hl : l = l0
        · rw [ite_eq_left hl, one_mul]
          exact hw l (by rw [hl]; exact hl0)
        · rw [ite_eq_right hl, zero_mul])
    simp only [hS, hT] at h
    exact h

end NavierStokes.SpectralProfile.Eigenpair

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Analysis Set Finset
open scoped RealInnerProductSpace

/-! ### The gradient pairing of two fields with weighted derivative tables -/

/-- **The weighted Frobenius product from weighted frame matrices.** For continuous linear maps
`T`, `T'` of `ℝ³` whose frame matrices, times real weights `w` and `w'`, are `A` and `A'`, the
Frobenius product `∑_k ⟨T e_k, T' e_k⟩` times `w w'` is `∑_{pq} A_pq A'_pq`. It is the Frobenius
identity in the spherical frame, entry by entry. The modules of the gradient rules use it with
`w = w' = sin β / cos² β`. -/
theorem weighted_sum_inner_apply_single_eq_of_frame (T T' : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) {w w' : ℝ}
    {A A' : Fin 3 → Fin 3 → ℝ}
    (hA : ∀ p q, w * ⟪frame θ φ p, T (frame θ φ q)⟫ = A p q)
    (hA' : ∀ p q, w' * ⟪frame θ φ p, T' (frame θ φ q)⟫ = A' p q) :
    w * w' * ∑ k : Fin 3,
      ⟪T (EuclideanSpace.single k 1), T' (EuclideanSpace.single k 1)⟫ =
      ∑ c : Fin 3 × Fin 3, A c.1 c.2 * A' c.1 c.2 := by
  rw [sum_inner_apply_single_eq_sum_inner_frame _ _ θ φ, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← hA p q, ← hA' p q]
  ring

/-- **A rule on the nodes of `[0, π/2]²` for the gradient pairing of two fields with weighted
derivative tables.** Let `s > 0`, let `u`, `v` have an integrable Frobenius product of
derivatives, and let their frame matrices of the derivative at `point (s tan β) θ φ`, for every
`φ`, times `sin β / cos² β`, be the values of tables `W`, `W'` of degree `(Mβ, Mθ)` for
`β ∈ (0, π/2)`, `θ ∈ (0, π)`. If `W_pq` and
`W'_pq` have the same parity about `0` and about `π/2` in each variable, then for `Mβ < 2N`,
`0 < P`, `Mθ ≤ P` the pairing `∫ ∑_k ⟨∂_k u, ∂_k v⟩` is `4π s³` times the sum over the nodes
`(j π/(2N), n π/(2P))` of the trapezoid weight times the sine weight times `∑_{pq} W_pq W'_pq`.
The integral over `ℝ³` is the integral over the quadrant
(`integral_eq_quadrant_of_compactified`), and the rule is
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_rule`. -/
theorem integral_sum_inner_fderiv_eq_nodes_of_tables {u v : ℝ^3 → ℝ^3} {s : ℝ} (hs : 0 < s)
    (hint : Integrable fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ u x (EuclideanSpace.single k 1), fderiv ℝ v x (EuclideanSpace.single k 1)⟫)
    {Mβ Mθ : ℕ} (W W' : Fin 3 → Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (hW : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi, ∀ (φ : ℝ) (p q : Fin 3),
      Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ p,
        fderiv ℝ u (point (s * Real.tan β) θ φ) (frame θ φ q)⟫ = (W p q).eval β θ)
    (hW' : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi, ∀ (φ : ℝ) (p q : Fin 3),
      Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ p,
        fderiv ℝ v (point (s * Real.tan β) θ φ) (frame θ φ q)⟫ = (W' p q).eval β θ)
    {N P : ℕ} (hN : Mβ < 2 * N) (hP : 0 < P) (hMP : Mθ ≤ P)
    (hβ0 : ∀ p q, ∃ e, ParityAtβ 0 e (W p q) ∧ ParityAtβ 0 e (W' p q))
    (hβπ : ∀ p q, ∃ e, ParityAtβ (Real.pi / 2) e (W p q) ∧ ParityAtβ (Real.pi / 2) e (W' p q))
    (hθ0 : ∀ p q, ∃ e, ParityAtθ 0 e (W p q) ∧ ParityAtθ 0 e (W' p q))
    (hθπ : ∀ p q, ∃ e, ParityAtθ (Real.pi / 2) e (W p q) ∧ ParityAtθ (Real.pi / 2) e (W' p q)) :
    ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ u x (EuclideanSpace.single k 1), fderiv ℝ v x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * s ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c : Fin 3 × Fin 3,
            (W c.1 c.2).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
              (W' c.1 c.2).eval (j * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) := by
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ c : Fin 3 × Fin 3, (W c.1 c.2).eval β θ * (W' c.1 c.2).eval β θ)
    (continuous_finsetSum _ fun c _ ↦
      ((W c.1 c.2).continuous_eval.mul (W' c.1 c.2).continuous_eval))
    (fun β hβ θ hθ φ ↦ by
      have e : Real.sin β ^ 2 / Real.cos β ^ 4 =
          Real.sin β / Real.cos β ^ 2 * (Real.sin β / Real.cos β ^ 2) := by ring
      rw [e]
      exact weighted_sum_inner_apply_single_eq_of_frame _ _ θ φ
        (fun p q ↦ hW β hβ θ hθ φ p q) (fun p q ↦ hW' β hβ θ hθ φ p q))
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ (fun c : Fin 3 × Fin 3 ↦ W c.1 c.2)
      (fun c ↦ W' c.1 c.2) (fun c _ ↦ hθπ c.1 c.2) β θ),
    integral_integral_sum_mul_mul_sin_eq_rule univ (fun c : Fin 3 × Fin 3 ↦ W c.1 c.2)
      (fun c ↦ W' c.1 c.2) hN hP hMP (fun c _ ↦ hβ0 c.1 c.2) (fun c _ ↦ hβπ c.1 c.2)
      (fun c _ ↦ hθ0 c.1 c.2) (fun c _ ↦ hθπ c.1 c.2)]

end PDE.CoordinateSystems.Spherical

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis Set Finset
open NavierStokes.SpectralProfile.CompactifiedTrig (weightedGradient eval_weightedGradient
  inner_frame_fderiv_field eval_weightedGradient_col_zero)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients gradientParityθ₀ gradientParityθπ
  nodeGramOf)
open scoped RealInnerProductSpace Topology

variable {M L : ℕ} (B B' : CandidateCoefficients M L) {β θ : ℝ}

/-! ### The later part: regularity and weighted derivative tables -/

/-- **The later part of a stored odd field of positive scale is a decaying field** in the
sense of level 8: it is the field plus `-1` times its first column, and both are decaying
fields. -/
theorem decayingFieldBounds_laterVelocity (hs : 0 < B.scale) :
    DecayingFieldBounds B.laterVelocity := by
  have h := (B.decayingFieldBounds hs).add
    ((B.firstColumn.decayingFieldBounds hs).const_smul (-1))
  have he : B.laterVelocity =
      fun x ↦ B.cartesianVelocity x + (-1 : ℝ) • B.firstColumn.cartesianVelocity x := by
    funext x
    rw [laterVelocity, neg_one_smul, sub_eq_add_neg]
  rw [he]
  exact h

/-- The weighted derivative tables `(sin β / cos² β) ⟪e_i, (Dv₁) e_j⟫` of the later columns and
of the swirl of a stored odd field: the second summand of `weightedGradientTrig`. -/
def laterWeightedGradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 3 + 3) (2 * L + 1) ℝ :=
  weightedGradient B.scale B.laterVelocityTrig i j

/-- The weighted derivative tables of a stored odd field are those of its first column plus
those of its later part. -/
theorem weightedGradientTrig_eq_add (i j : Fin 3) :
    B.weightedGradientTrig i j =
      B.firstColumn.weightedGradientTrig i j + B.laterWeightedGradientTrig i j := rfl

/-- **The weighted frame matrix of the derivative of the later part is the value of its
weighted derivative tables**, at every point of compactified radius `β ∈ (0, π/2)` and polar
angle `θ ∈ (0, π)`. Near the point the later part is the field of its tables, whose frame
matrix is the gradient table. -/
theorem inner_frame_fderiv_laterVelocity_weighted (hs : 0 < B.scale)
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ i,
      fderiv ℝ B.laterVelocity (point (B.scale * Real.tan β) θ φ) (frame θ φ j)⟫ =
        (B.laterWeightedGradientTrig i j).eval β θ := by
  have hr := mul_tan_pos hs hβ
  have hx := point_notMem_symmetryAxis hr hθ φ
  have hc : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have h1 := inner_frame_fderiv_field (Nβ := 2 * M + 3 + 3) (Nθ := 2 * L + 1) hs hβ hθ φ
    B.laterVelocityTrig_supported le_rfl le_rfl i j
  rw [(B.laterVelocity_eventuallyEq hx).fderiv_eq, h1, laterWeightedGradientTrig,
    eval_weightedGradient B.scale B.laterVelocityTrig hc θ le_rfl le_rfl i j]

/-- The weighted derivative tables of the later part have the parities `gradientParityθπ` about
`θ = π/2`. -/
theorem laterWeightedGradientTrig_parityAtθ_pi_div_two (i j : Fin 3) :
    ParityAtθ (Real.pi / 2) (gradientParityθπ i j) (B.laterWeightedGradientTrig i j) := by
  have h0 := B.laterVelocityTrig_parityAtθ_pi_div_two 0
  have h1 := B.laterVelocityTrig_parityAtθ_pi_div_two 1
  have h2 := B.laterVelocityTrig_parityAtθ_pi_div_two 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  exact B.laterVelocityTrig_supported.weightedGradient_parityAtθ_pi_div_two_of_odd B.scale h0 h1
    h2 le_rfl le_rfl i j

/-! ### The tables of the two parts -/

/-- **Every column sum is differentiable**, for every stored odd field, every component, every
column and every `β`: it is a finite combination of radial modes or of sines. -/
theorem differentiableAt_columnValue (c : Fin 3) (l : Fin L) (β : ℝ) :
    DifferentiableAt ℝ (B.columnValue c l) β := by
  have h0 : DifferentiableAt ℝ (fun t ↦ radialEvaluation M l t (fun m ↦ B.radial m l)) β :=
    (hasDerivAt_radialEvaluation M l (fun m ↦ B.radial m l) β).differentiableAt
  have h1 : DifferentiableAt ℝ
      (fun t ↦ radialEvaluation (M + 1) l t (fun m ↦ B.overwrittenPolar m l)) β :=
    (hasDerivAt_radialEvaluation (M + 1) l (fun m ↦ B.overwrittenPolar m l) β).differentiableAt
  have h2 : DifferentiableAt ℝ (fun t ↦ ∑ m : Fin M, B.swirl m l * evenSineMode m t) β :=
    (HasDerivAt.fun_sum fun (m : Fin M) _ ↦
      (hasDerivAt_evenSineMode m β).const_mul (B.swirl m l)).differentiableAt
  fin_cases c
  exacts [h0, h1, h2]

/-- The radial table of the later part as a sum over the columns: the case `p = (1, 0)` of
`eval_part_velocityTrig`. -/
theorem eval_laterVelocityTrig_zero_eq_sum (β θ : ℝ) :
    (B.laterVelocityTrig 0).eval β θ =
      ∑ l : Fin L, partMask 1 0 l * B.columnValue 0 l β * scalarAngularBasis L l θ := by
  have h := B.eval_part_velocityTrig (1, 0) β θ
  rw [ite_eq_right (show ¬((1 : Fin 2), (0 : Fin 3)).1 = 0 by decide)] at h
  exact h

/-- The polar table of the later part as a sum over the columns: the case `p = (1, 1)` of
`eval_part_velocityTrig`. -/
theorem eval_laterVelocityTrig_one_eq_sum (β θ : ℝ) :
    (B.laterVelocityTrig 1).eval β θ =
      ∑ l : Fin L, partMask 1 1 l * B.columnValue 1 l β * polarAngularBasis L l θ := by
  have h := B.eval_part_velocityTrig (1, 1) β θ
  rw [ite_eq_right (show ¬((1 : Fin 2), (1 : Fin 3)).1 = 0 by decide)] at h
  exact h

/-- **The tables of the first column in closed form**: for every stored odd field there are
functions `ρ`, `σ` of `β` with `U_0 = ρ(β) cos θ`, `U_1 = σ(β) sin θ` and `U_2 = 0` at all
`β`, `θ`. The scalar and the polar basis function of the column `0` are `cos θ` and `sin θ`,
and the first column has no swirl. -/
theorem exists_eval_firstColumn_velocityTrig :
    ∃ ρ σ : ℝ → ℝ, (∀ β θ, (B.firstColumn.velocityTrig 0).eval β θ = ρ β * Real.cos θ) ∧
      (∀ β θ, (B.firstColumn.velocityTrig 1).eval β θ = σ β * Real.sin θ) ∧
      ∀ β θ, (B.firstColumn.velocityTrig 2).eval β θ = 0 := by
  have h0 : ∀ β θ, (B.firstColumn.velocityTrig 0).eval β θ =
      (∑ l : Fin L, if l.val = 0 then radialEvaluation M l β (fun m ↦ B.radial m l) else 0) *
        Real.cos θ := fun β θ ↦ by
    rw [B.eval_firstColumn_velocityTrig_zero, sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.val = 0
    · rw [ite_eq_left hl, ite_eq_left hl, firstScalarAngularBasis l hl]
    · rw [ite_eq_right hl, ite_eq_right hl, zero_mul]
  have h1 : ∀ β θ, (B.firstColumn.velocityTrig 1).eval β θ =
      (∑ l : Fin L, if l.val = 0 then
        radialEvaluation (M + 1) l β (fun m ↦ B.overwrittenPolar m l) else 0) *
        Real.sin θ := fun β θ ↦ by
    rw [B.eval_firstColumn_velocityTrig_one, sum_mul]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.val = 0
    · rw [ite_eq_left hl, ite_eq_left hl, firstPolarAngularBasis l hl]
    · rw [ite_eq_right hl, ite_eq_right hl, zero_mul]
  have h2 : ∀ β θ, (B.firstColumn.velocityTrig 2).eval β θ = 0 := fun β θ ↦ by
    rw [show B.firstColumn.velocityTrig 2 = B.firstColumn.swirlTrig from rfl,
      OddCoefficients.eval_swirlTrig, OddCoefficients.swirlComponent]
    simp [firstColumn]
  exact ⟨_, _, h0, h1, h2⟩

/-- **Four combinations of the weighted derivative tables of the later part as sums over the
columns `l ≥ 1`.** For every stored odd field and every `β` there are coefficients that vanish
on the column `0` such that, at every `θ`, the entries `(r,r)`, `(θ,r)`, `(r,θ)` are
`∑ k_l S_l`, `∑ k_l T_l`, `∑ k_l T_l`, and `sin θ` times the sum of the entries `(θ,θ)` and
`(φ,φ)` is `sin θ ∑ k_l S_l`. The tables and their derivatives are sums over the columns; the
last statement uses the Legendre equation `cos θ T_l + sin θ T_l' = (2l+1)(2l+2) sin θ S_l`. -/
theorem exists_eval_laterWeightedGradientTrig (β : ℝ) :
    ∃ k00 k10 k01 kd : Fin L → ℝ,
      (∀ l : Fin L, l.val = 0 → k00 l = 0 ∧ k10 l = 0 ∧ k01 l = 0 ∧ kd l = 0) ∧
      ∀ θ : ℝ,
        (B.laterWeightedGradientTrig 0 0).eval β θ =
          ∑ l : Fin L, k00 l * scalarAngularBasis L l θ ∧
        (B.laterWeightedGradientTrig 1 0).eval β θ =
          ∑ l : Fin L, k10 l * polarAngularBasis L l θ ∧
        (B.laterWeightedGradientTrig 0 1).eval β θ =
          ∑ l : Fin L, k01 l * polarAngularBasis L l θ ∧
        ((B.laterWeightedGradientTrig 1 1).eval β θ +
            (B.laterWeightedGradientTrig 2 2).eval β θ) * Real.sin θ =
          (∑ l : Fin L, kd l * scalarAngularBasis L l θ) * Real.sin θ := by
  have hU0 := B.eval_laterVelocityTrig_zero_eq_sum
  have hU1 := B.eval_laterVelocityTrig_one_eq_sum
  have hS := B.laterVelocityTrig_supported
  have hd0 : ∀ θ : ℝ, (B.laterVelocityTrig 0).dβ.eval β θ = ∑ l : Fin L,
      partMask 1 0 l * deriv (B.columnValue 0 l) β * scalarAngularBasis L l θ := fun θ ↦
    OddCoefficients.eval_dβ_of_eq_sum (univ : Finset (Fin L)) (B.laterVelocityTrig 0)
      (fun l t ↦ partMask 1 0 l * B.columnValue 0 l t)
      (fun l t ↦ partMask 1 0 l * deriv (B.columnValue 0 l) t)
      (fun l ↦ scalarAngularBasis L l) hU0
      (fun l t ↦ (B.differentiableAt_columnValue 0 l t).hasDerivAt.const_mul _) β θ
  have hd1 : ∀ θ : ℝ, (B.laterVelocityTrig 1).dβ.eval β θ = ∑ l : Fin L,
      partMask 1 1 l * deriv (B.columnValue 1 l) β * polarAngularBasis L l θ := fun θ ↦
    OddCoefficients.eval_dβ_of_eq_sum (univ : Finset (Fin L)) (B.laterVelocityTrig 1)
      (fun l t ↦ partMask 1 1 l * B.columnValue 1 l t)
      (fun l t ↦ partMask 1 1 l * deriv (B.columnValue 1 l) t)
      (fun l ↦ polarAngularBasis L l) hU1
      (fun l t ↦ (B.differentiableAt_columnValue 1 l t).hasDerivAt.const_mul _) β θ
  have ht0 : ∀ θ : ℝ, (B.laterVelocityTrig 0).dθ.eval β θ = ∑ l : Fin L,
      partMask 1 0 l * B.columnValue 0 l β * -polarAngularBasis L l θ := fun θ ↦
    OddCoefficients.eval_dθ_of_eq_sum (univ : Finset (Fin L)) (B.laterVelocityTrig 0)
      (fun l t ↦ partMask 1 0 l * B.columnValue 0 l t) (fun l ↦ scalarAngularBasis L l)
      (fun l t ↦ -polarAngularBasis L l t) hU0
      (fun l t ↦ hasDerivAt_scalarAngularBasis L l t) β θ
  have ht1 : ∀ θ : ℝ, (B.laterVelocityTrig 1).dθ.eval β θ = ∑ l : Fin L,
      partMask 1 1 l * B.columnValue 1 l β * deriv (polarAngularBasis L l) θ := fun θ ↦
    OddCoefficients.eval_dθ_of_eq_sum (univ : Finset (Fin L)) (B.laterVelocityTrig 1)
      (fun l t ↦ partMask 1 1 l * B.columnValue 1 l t) (fun l ↦ polarAngularBasis L l)
      (fun l t ↦ deriv (polarAngularBasis L l) t) hU1
      (fun l t ↦ (hasDerivAt_polarAngularBasis L l t).differentiableAt.hasDerivAt) β θ
  have h00 : ∀ θ : ℝ, (B.laterWeightedGradientTrig 0 0).eval β θ = ∑ l : Fin L,
      (1 / B.scale * (Real.sin β * (Real.cos β * (partMask 1 0 l * deriv (B.columnValue 0 l) β) -
        Real.sin β * (partMask 1 0 l * B.columnValue 0 l β)))) *
          scalarAngularBasis L l θ := fun θ ↦ by
    rw [laterWeightedGradientTrig,
      eval_weightedGradient_col_zero B.scale B.laterVelocityTrig β θ le_rfl le_rfl 0, hd0 θ,
      hU0 β θ, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have h10 : ∀ θ : ℝ, (B.laterWeightedGradientTrig 1 0).eval β θ = ∑ l : Fin L,
      (1 / B.scale * (Real.sin β * (Real.cos β * (partMask 1 1 l * deriv (B.columnValue 1 l) β) -
        Real.sin β * (partMask 1 1 l * B.columnValue 1 l β)))) *
          polarAngularBasis L l θ := fun θ ↦ by
    rw [laterWeightedGradientTrig,
      eval_weightedGradient_col_zero B.scale B.laterVelocityTrig β θ le_rfl le_rfl 1, hd1 θ,
      hU1 β θ, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have h01 : ∀ θ : ℝ, (B.laterWeightedGradientTrig 0 1).eval β θ = ∑ l : Fin L,
      -(1 / B.scale * (partMask 1 0 l * B.columnValue 0 l β +
        partMask 1 1 l * B.columnValue 1 l β)) * polarAngularBasis L l θ := fun θ ↦ by
    rw [laterWeightedGradientTrig,
      hS.eval_weightedGradient_zero_one B.scale β θ le_rfl le_rfl, ht0 θ, hU1 β θ,
      ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have hdd : ∀ θ : ℝ, ((B.laterWeightedGradientTrig 1 1).eval β θ +
      (B.laterWeightedGradientTrig 2 2).eval β θ) * Real.sin θ =
      (∑ l : Fin L, (1 / B.scale * (2 * (partMask 1 0 l * B.columnValue 0 l β) +
        angularEigenvalue l * (partMask 1 1 l * B.columnValue 1 l β))) *
          scalarAngularBasis L l θ) * Real.sin θ := fun θ ↦ by
    have hang : Real.sin θ * (∑ l : Fin L,
          partMask 1 1 l * B.columnValue 1 l β * deriv (polarAngularBasis L l) θ) +
        Real.cos θ * (∑ l : Fin L,
          partMask 1 1 l * B.columnValue 1 l β * polarAngularBasis L l θ) =
        Real.sin θ * ∑ l : Fin L, partMask 1 1 l * B.columnValue 1 l β *
          (angularEigenvalue l * scalarAngularBasis L l θ) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by
        linear_combination (partMask 1 1 l * B.columnValue 1 l β) *
          cos_mul_polarAngularBasis_add_sin_mul_deriv L l θ
    have hk : (∑ l : Fin L, (1 / B.scale * (2 * (partMask 1 0 l * B.columnValue 0 l β) +
          angularEigenvalue l * (partMask 1 1 l * B.columnValue 1 l β))) *
            scalarAngularBasis L l θ) =
        1 / B.scale * (2 * (∑ l : Fin L,
            partMask 1 0 l * B.columnValue 0 l β * scalarAngularBasis L l θ) +
          ∑ l : Fin L, partMask 1 1 l * B.columnValue 1 l β *
            (angularEigenvalue l * scalarAngularBasis L l θ)) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun l _ ↦ by ring
    have e11 := hS.eval_weightedGradient_one_one (Nβ := 2 * M + 3 + 3) (Nθ := 2 * L + 1)
      B.scale β θ le_rfl le_rfl
    have e22 := hS.eval_weightedGradient_two_two_mul_sin (Nβ := 2 * M + 3 + 3)
      (Nθ := 2 * L + 1) B.scale β θ le_rfl le_rfl
    rw [ht1 θ, hU0 β θ] at e11
    rw [hU0 β θ, hU1 β θ] at e22
    rw [hk]
    simp only [laterWeightedGradientTrig]
    linear_combination Real.sin θ * e11 + e22 + (1 / B.scale) * hang
  have hvan : ∀ l : Fin L, l.val = 0 →
      1 / B.scale * (Real.sin β * (Real.cos β * (partMask 1 0 l * deriv (B.columnValue 0 l) β) -
        Real.sin β * (partMask 1 0 l * B.columnValue 0 l β))) = 0 ∧
      1 / B.scale * (Real.sin β * (Real.cos β * (partMask 1 1 l * deriv (B.columnValue 1 l) β) -
        Real.sin β * (partMask 1 1 l * B.columnValue 1 l β))) = 0 ∧
      -(1 / B.scale * (partMask 1 0 l * B.columnValue 0 l β +
        partMask 1 1 l * B.columnValue 1 l β)) = 0 ∧
      1 / B.scale * (2 * (partMask 1 0 l * B.columnValue 0 l β) +
        angularEigenvalue l * (partMask 1 1 l * B.columnValue 1 l β)) = 0 := fun l hl ↦ by
    have hm0 : partMask 1 0 (l : ℕ) = 0 := by simp [partMask, hl]
    have hm1 : partMask 1 1 (l : ℕ) = 0 := by simp [partMask, hl]
    simp [hm0, hm1]
  exact ⟨_, _, _, _, hvan, fun θ ↦ ⟨h00 θ, h10 θ, h01 θ, hdd θ⟩⟩

/-! ### The cross term -/

/-- **In `θ` the weighted derivative tables of the first column of one stored odd field are
orthogonal to those of the later part of another**, at every `β`:
`∫₀^{π/2} (∑_{ij} W_ij W'_ij) sin θ dθ = 0`. On `(0, π/2)` the sum of the nine products is
`cos θ` times a combination of the scalar basis functions of the columns `l ≥ 1` plus `sin θ`
times a combination of the polar ones. -/
theorem integral_sum_firstColumn_weightedGradientTrig_mul_later_mul_sin (β : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (∑ c : Fin 3 × Fin 3,
      (B.firstColumn.weightedGradientTrig c.1 c.2).eval β θ *
        (B'.laterWeightedGradientTrig c.1 c.2).eval β θ) * Real.sin θ = 0 := by
  obtain ⟨ρ, σ, h0, h1, h2⟩ := B.exists_eval_firstColumn_velocityTrig
  obtain ⟨a, b, e, hF⟩ := B.firstColumn.exists_eval_weightedGradientTrig_of_axial h0 h1 h2 β
  obtain ⟨k00, k10, k01, kd, hk, hL⟩ := B'.exists_eval_laterWeightedGradientTrig β
  have hV : ∀ θ : ℝ, ∑ l : Fin L, (a * k00 l + e * kd l) * scalarAngularBasis L l θ =
      a * (∑ l : Fin L, k00 l * scalarAngularBasis L l θ) +
        e * ∑ l : Fin L, kd l * scalarAngularBasis L l θ := fun θ ↦ by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have hW : ∀ θ : ℝ, ∑ l : Fin L, (b * k10 l + -e * k01 l) * polarAngularBasis L l θ =
      b * (∑ l : Fin L, k10 l * polarAngularBasis L l θ) +
        -e * ∑ l : Fin L, k01 l * polarAngularBasis L l θ := fun θ ↦ by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  refine (intervalIntegral_congr_Ioo (g := fun θ ↦
      (Real.cos θ * (∑ l : Fin L, (a * k00 l + e * kd l) * scalarAngularBasis L l θ) +
        Real.sin θ * (∑ l : Fin L, (b * k10 l + -e * k01 l) * polarAngularBasis L l θ)) *
          Real.sin θ) (by positivity) fun θ hθ ↦ ?_).trans
    (integral_cos_mul_scalar_add_sin_mul_polar_mul_sin
      (fun l hl ↦ by
        have h := hk l hl
        change a * k00 l + e * kd l = 0
        rw [h.1, h.2.2.2, mul_zero, mul_zero, add_zero])
      (fun l hl ↦ by
        have h := hk l hl
        change b * k10 l + -e * k01 l = 0
        rw [h.2.1, h.2.2.1, mul_zero, mul_zero, add_zero]))
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).ne'
  obtain ⟨f00, f10, f01, f11, f22, f02, f12, f20, f21⟩ := hF θ hsin
  obtain ⟨l00, l10, l01, ldd⟩ := hL θ
  rw [hV θ, hW θ, ← l00, ← l10, ← l01]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [f00, f10, f01, f11, f22, f02, f12, f20, f21]
  linear_combination (e * Real.cos θ) * ldd

/-- The weighted Frobenius product of the derivatives of the first column of one stored odd
field and of the later part of another, of one scale, is the sum of the nine products of their
weighted derivative tables. -/
theorem weighted_sum_inner_fderiv_firstColumn_laterVelocity_point (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi)
    (φ : ℝ) :
    Real.sin β ^ 2 / Real.cos β ^ 4 * ∑ k : Fin 3,
      ⟪fderiv ℝ B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
          (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity (point (B.scale * Real.tan β) θ φ)
          (EuclideanSpace.single k 1)⟫ =
      ∑ c : Fin 3 × Fin 3, (B.firstColumn.weightedGradientTrig c.1 c.2).eval β θ *
        (B'.laterWeightedGradientTrig c.1 c.2).eval β θ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have h0 : ∀ p q : Fin 3, Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ p,
      fderiv ℝ B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
        (frame θ φ q)⟫ = (B.firstColumn.weightedGradientTrig p q).eval β θ := fun p q ↦ by
    have h := B.firstColumn.inner_frame_fderiv_weighted hs hβ hθ φ p q
    simpa only [firstColumn_scale] using h
  have h1 : ∀ p q : Fin 3, Real.sin β / Real.cos β ^ 2 * ⟪frame θ φ p,
      fderiv ℝ B'.laterVelocity (point (B.scale * Real.tan β) θ φ) (frame θ φ q)⟫ =
        (B'.laterWeightedGradientTrig p q).eval β θ := fun p q ↦ by
    have h := B'.inner_frame_fderiv_laterVelocity_weighted hs' hβ hθ φ p q
    rwa [hss] at h
  have e : Real.sin β ^ 2 / Real.cos β ^ 4 =
      Real.sin β / Real.cos β ^ 2 * (Real.sin β / Real.cos β ^ 2) := by ring
  rw [e]
  exact weighted_sum_inner_apply_single_eq_of_frame _ _ θ φ h0 h1

/-- **The gradient of the first column of a stored odd field is `L²`-orthogonal to the gradient
of the later part of another field of the same scale**: `∫ ∑_k ⟨∂_k v₀, ∂_k v₁'⟩ = 0`. In the
compactified variables the integral over `θ` of the nine products of the weighted derivative
tables vanishes for every `β`. -/
theorem integral_sum_inner_fderiv_firstColumn_laterVelocity (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
      fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ = 0 := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint : Integrable (fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫) :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two
      ((B.firstColumn.decayingFieldBounds hs).memLp_two_fderiv_apply _)
      ((B'.decayingFieldBounds_laterVelocity hs').memLp_two_fderiv_apply _)
  rw [integral_eq_quadrant_of_compactified hint hs
    (G := fun β θ ↦ ∑ c : Fin 3 × Fin 3, (B.firstColumn.weightedGradientTrig c.1 c.2).eval β θ *
      (B'.laterWeightedGradientTrig c.1 c.2).eval β θ)
    (continuous_finsetSum _ fun c _ ↦
      ((B.firstColumn.weightedGradientTrig c.1 c.2).continuous_eval.mul
        (B'.laterWeightedGradientTrig c.1 c.2).continuous_eval))
    (fun β hβ θ hθ φ ↦
      B.weighted_sum_inner_fderiv_firstColumn_laterVelocity_point B' hs hss hβ hθ φ)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ
      (fun c : Fin 3 × Fin 3 ↦ B.firstColumn.weightedGradientTrig c.1 c.2)
      (fun c ↦ B'.laterWeightedGradientTrig c.1 c.2) (fun c _ ↦
        ⟨_, B.firstColumn.weightedGradientTrig_parityAtθ_pi_div_two c.1 c.2,
          B'.laterWeightedGradientTrig_parityAtθ_pi_div_two c.1 c.2⟩) β θ)]
  simp only [B.integral_sum_firstColumn_weightedGradientTrig_mul_later_mul_sin B',
    intervalIntegral.integral_zero, mul_zero]

/-! ### The split -/

/-- Away from the origin the derivative of a stored odd field is the derivative of its first
column plus the derivative of its later part: both parts are differentiable there. -/
theorem fderiv_cartesianVelocity_eq_add {x : ℝ^3} (hx : x ≠ 0) :
    fderiv ℝ B.cartesianVelocity x =
      fderiv ℝ B.firstColumn.cartesianVelocity x + fderiv ℝ B.laterVelocity x := by
  rw [B.cartesianVelocity_eq_add]
  exact fderiv_fun_add (B.firstColumn.differentiable_cartesianVelocity _)
    ((B.contDiffAt_laterVelocity hx).differentiableAt (by norm_num))

/-- **The gradient pairing of two stored odd fields of one scale splits by columns**:
`∫ ∑_k ⟨∂_k v, ∂_k v'⟩ = ∫ ∑_k ⟨∂_k v₀, ∂_k v₀'⟩ + ∫ ∑_k ⟨∂_k v₁, ∂_k v₁'⟩` for the first columns
`v₀`, `v₀'` and the later parts `v₁`, `v₁'`. The derivatives split away from the origin, and the
two cross terms vanish (`integral_sum_inner_fderiv_firstColumn_laterVelocity`). -/
theorem integral_sum_inner_fderiv_pair_eq_add (hs : 0 < B.scale) (hss : B'.scale = B.scale) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      (∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) +
        ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have m0 := fun k : Fin 3 ↦ (B.firstColumn.decayingFieldBounds hs).memLp_two_fderiv_apply
    (EuclideanSpace.single k (1 : ℝ))
  have m0' := fun k : Fin 3 ↦ (B'.firstColumn.decayingFieldBounds hs').memLp_two_fderiv_apply
    (EuclideanSpace.single k (1 : ℝ))
  have m1 := fun k : Fin 3 ↦ (B.decayingFieldBounds_laterVelocity hs).memLp_two_fderiv_apply
    (EuclideanSpace.single k (1 : ℝ))
  have m1' := fun k : Fin 3 ↦ (B'.decayingFieldBounds_laterVelocity hs').memLp_two_fderiv_apply
    (EuclideanSpace.single k (1 : ℝ))
  have h00 : Integrable fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two (m0 k) (m0' k)
  have h01 : Integrable fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two (m0 k) (m1' k)
  have h10 : Integrable fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two (m1 k) (m0' k)
  have h11 : Integrable fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two (m1 k) (m1' k)
  have hae : (fun x ↦ ∑ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫) =ᵐ[volume] fun x ↦
      ((∑ k : Fin 3, ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) +
        ∑ k : Fin 3, ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫) +
      ((∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) +
        ∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫) := by
    filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
    have hk : ∀ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
        ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
            fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ +
          ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
            fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ +
          (⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
              fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ +
            ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
              fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫) := fun k ↦ by
      rw [B.fderiv_cartesianVelocity_eq_add hx, B'.fderiv_cartesianVelocity_eq_add hx,
        _root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right, inner_add_right]
    rw [sum_congr rfl fun k _ ↦ hk k, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hcross : ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
      fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ = 0 := by
    rw [← B'.integral_sum_inner_fderiv_firstColumn_laterVelocity B hs' hss.symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      sum_congr rfl fun k _ ↦ real_inner_comm _ _)
  have ha : Integrable fun x ↦
      (∑ k : Fin 3, ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) +
        ∑ k : Fin 3, ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ := h00.add h01
  have hb : Integrable fun x ↦
      (∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) +
        ∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ := h10.add h11
  rw [integral_congr_ae hae, integral_add ha hb, integral_add h00 h01, integral_add h10 h11,
    B.integral_sum_inner_fderiv_firstColumn_laterVelocity B' hs hss, hcross, add_zero, zero_add]

/-! ### The rules on the nodes of `[0, π/2]` -/

/-- Every weighted derivative table of the later part is odd about `β = 0`. -/
theorem laterWeightedGradientTrig_parityAtβ_zero (i j : Fin 3) :
    ParityAtβ 0 false (B.laterWeightedGradientTrig i j) :=
  B.laterVelocityTrig_supported.weightedGradient_parityAtβ_zero B.scale
    (B.laterVelocityTrig_parityAtβ_zero 0) (B.laterVelocityTrig_parityAtβ_zero 1)
    (B.laterVelocityTrig_parityAtβ_zero 2) le_rfl le_rfl i j

/-- Every weighted derivative table of the later part is odd about `β = π/2`. -/
theorem laterWeightedGradientTrig_parityAtβ_pi_div_two (i j : Fin 3) :
    ParityAtβ (Real.pi / 2) false (B.laterWeightedGradientTrig i j) :=
  B.laterVelocityTrig_supported.weightedGradient_parityAtβ_pi_div_two B.scale
    (B.laterVelocityTrig_parityAtβ_pi_div_two 0) (B.laterVelocityTrig_parityAtβ_pi_div_two 1)
    (B.laterVelocityTrig_parityAtβ_pi_div_two 2) le_rfl le_rfl i j

/-- The weighted derivative tables of the later part have the parities `gradientParityθ₀` about
`θ = 0`. -/
theorem laterWeightedGradientTrig_parityAtθ_zero (i j : Fin 3) :
    ParityAtθ 0 (gradientParityθ₀ i j) (B.laterWeightedGradientTrig i j) := by
  have h0 := B.laterVelocityTrig_parityAtθ_zero 0
  have h1 := B.laterVelocityTrig_parityAtθ_zero 1
  have h2 := B.laterVelocityTrig_parityAtθ_zero 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  exact B.laterVelocityTrig_supported.weightedGradient_parityAtθ_zero B.scale h0 h1 h2 le_rfl
    le_rfl i j

/-- **The gradient pairing of the later parts of two stored odd fields as a node sum.** For the
same positive scale `s` and every `N`, `P` with `2M + 6 < 2N`, `2L + 1 ≤ P`,
`∫ ∑_k ⟨∂_k v₁, ∂_k v₁'⟩ = 4π s³ ∑_{j ≤ N} ∑_{n ≤ P} τ_j ω_n ∑_{pq} (w ∇v₁)_pq (w ∇v₁')_pq` at the
nodes `(j π/(2N), n π/(2P))`, with the trapezoid weights `τ` and the sine weights `ω`. The
weighted derivative tables are odd about `β = 0` and about `β = π/2`. -/
theorem integral_sum_inner_fderiv_laterVelocity_eq_nodes (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N) (hLP : 2 * L + 1 ≤ P) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c : Fin 3 × Fin 3,
            (B.laterWeightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.laterWeightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint : Integrable (fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.laterVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.laterVelocity x (EuclideanSpace.single k 1)⟫) :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two
      ((B.decayingFieldBounds_laterVelocity hs).memLp_two_fderiv_apply _)
      ((B'.decayingFieldBounds_laterVelocity hs').memLp_two_fderiv_apply _)
  exact integral_sum_inner_fderiv_eq_nodes_of_tables hs hint
    B.laterWeightedGradientTrig B'.laterWeightedGradientTrig
    (fun β hβ θ hθ φ p q ↦ B.inner_frame_fderiv_laterVelocity_weighted hs hβ hθ φ p q)
    (fun β hβ θ hθ φ p q ↦ by
      have h := B'.inner_frame_fderiv_laterVelocity_weighted hs' hβ hθ φ p q
      rwa [hss] at h)
    hN (by omega) hLP
    (fun p q ↦ ⟨_, B.laterWeightedGradientTrig_parityAtβ_zero p q,
      B'.laterWeightedGradientTrig_parityAtβ_zero p q⟩)
    (fun p q ↦ ⟨_, B.laterWeightedGradientTrig_parityAtβ_pi_div_two p q,
      B'.laterWeightedGradientTrig_parityAtβ_pi_div_two p q⟩)
    (fun p q ↦ ⟨_, B.laterWeightedGradientTrig_parityAtθ_zero p q,
      B'.laterWeightedGradientTrig_parityAtθ_zero p q⟩)
    (fun p q ↦ ⟨_, B.laterWeightedGradientTrig_parityAtθ_pi_div_two p q,
      B'.laterWeightedGradientTrig_parityAtθ_pi_div_two p q⟩)

/-- **The gradient pairing of the first columns of two stored odd fields as a node sum.** For
the same positive scale `s` and every `N`, `P` with `2M + 6 < 2N`, `2L + 1 ≤ P`,
`∫ ∑_k ⟨∂_k v₀, ∂_k v₀'⟩ = 4π s³ ∑_{j ≤ N} ∑_{n ≤ P} τ_j ω_n ∑_{pq} (w ∇v₀)_pq (w ∇v₀')_pq` at
the nodes `(j π/(2N), n π/(2P))`, with level 8's tables of the first columns, which are even
about `β = 0` and odd about `β = π/2`. Level 8 has this right side for the integrand written
with `PDE.partialDeriv` (`OddCoefficients.integral_gradient_cartesianVelocity_eq_nodes`). The
proof is `integral_sum_inner_fderiv_eq_nodes_of_tables` with the parities of level 8's
tables. -/
theorem integral_sum_inner_fderiv_firstColumn_eq_nodes (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N) (hLP : 2 * L + 1 ≤ P) :
    ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c : Fin 3 × Fin 3,
            (B.firstColumn.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.firstColumn.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have hint : Integrable (fun x ↦ ∑ k : Fin 3,
      ⟪fderiv ℝ B.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.firstColumn.cartesianVelocity x (EuclideanSpace.single k 1)⟫) :=
    integrable_finsetSum _ fun k _ ↦ integrable_inner_of_memLp_two
      ((B.firstColumn.decayingFieldBounds hs).memLp_two_fderiv_apply _)
      ((B'.firstColumn.decayingFieldBounds hs').memLp_two_fderiv_apply _)
  exact integral_sum_inner_fderiv_eq_nodes_of_tables hs hint
    B.firstColumn.weightedGradientTrig B'.firstColumn.weightedGradientTrig
    (fun β hβ θ hθ φ p q ↦ by
      have h := B.firstColumn.inner_frame_fderiv_weighted hs hβ hθ φ p q
      simpa only [firstColumn_scale] using h)
    (fun β hβ θ hθ φ p q ↦ by
      have h := B'.firstColumn.inner_frame_fderiv_weighted hs' hβ hθ φ p q
      simpa only [firstColumn_scale, hss] using h)
    hN (by omega) hLP
    (fun p q ↦ ⟨_, B.firstColumn.weightedGradientTrig_parityAtβ_zero p q,
      B'.firstColumn.weightedGradientTrig_parityAtβ_zero p q⟩)
    (fun p q ↦ ⟨_, B.firstColumn.weightedGradientTrig_parityAtβ_pi_div_two p q,
      B'.firstColumn.weightedGradientTrig_parityAtβ_pi_div_two p q⟩)
    (fun p q ↦ ⟨_, B.firstColumn.weightedGradientTrig_parityAtθ_zero p q,
      B'.firstColumn.weightedGradientTrig_parityAtθ_zero p q⟩)
    (fun p q ↦ ⟨_, B.firstColumn.weightedGradientTrig_parityAtθ_pi_div_two p q,
      B'.firstColumn.weightedGradientTrig_parityAtθ_pi_div_two p q⟩)

/-- **The gradient pairing of two stored odd fields as a sum over the nodes of `[0, π/2]`.** For
stored odd fields `B`, `B'` with the same positive scale `s` and every `N`, `P` with
`2M + 6 < 2N`, `2L + 1 ≤ P`, `∫ ∑_k ⟨∂_k v, ∂_k v'⟩` is `4π s³` times the sum over the nodes
`(j π/(2N), n π/(2P))` of `τ_j ω_n ∑_{pq} ((w ∇v₀)_pq (w ∇v₀')_pq + (w ∇v₁)_pq (w ∇v₁')_pq)`: the
weighted derivative tables of the first columns and of the later parts are paired separately,
with the positive weights of the trapezoid and the sine rule. The rule has no remainder. -/
theorem integral_sum_inner_fderiv_pair_eq_nodes (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N) (hLP : 2 * L + 1 ≤ P) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ B'.cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c : Fin 3 × Fin 3,
            ((B.firstColumn.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.firstColumn.weightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) +
            (B.laterWeightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.laterWeightedGradientTrig c.1 c.2).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P))) := by
  rw [B.integral_sum_inner_fderiv_pair_eq_add B' hs hss,
    B.integral_sum_inner_fderiv_firstColumn_eq_nodes B' hs hss hN hLP,
    B.integral_sum_inner_fderiv_laterVelocity_eq_nodes B' hs hss hN hLP, ← mul_add,
    ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]

/-! ### The Gram matrix of the gradients of a family from node values -/

/-- The eighteen weighted derivative tables of the two parts of a stored odd field: the first
column (`p.1 = 0`) and the later columns with the swirl (`p.1 = 1`), in the frame entry
`(p.2.1, p.2.2)`. -/
def partWeightedGradientTrig (p : Fin 2 × (Fin 3 × Fin 3)) :
    TrigPoly2 (2 * M + 3 + 3) (2 * L + 1) ℝ :=
  if p.1 = 0 then B.firstColumn.weightedGradientTrig p.2.1 p.2.2
  else B.laterWeightedGradientTrig p.2.1 p.2.2

/-- The sum over the eighteen tables of the products of two fields is the sum over the nine
frame entries of the products of the first columns plus the products of the later parts. -/
theorem sum_partWeightedGradientTrig_mul (β θ : ℝ) :
    ∑ p : Fin 2 × (Fin 3 × Fin 3), (B.partWeightedGradientTrig p).eval β θ *
        (B'.partWeightedGradientTrig p).eval β θ =
      ∑ c : Fin 3 × Fin 3, ((B.firstColumn.weightedGradientTrig c.1 c.2).eval β θ *
          (B'.firstColumn.weightedGradientTrig c.1 c.2).eval β θ +
        (B.laterWeightedGradientTrig c.1 c.2).eval β θ *
          (B'.laterWeightedGradientTrig c.1 c.2).eval β θ) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
  simp [partWeightedGradientTrig]

/-- The value of the weighted derivative table `p` of a stored odd field at the node `(a, b)`
of the rule with `N + 1` nodes `a π / (2N)` in `β` and `P + 1` nodes `b π / (2P)` in `θ`. -/
def partGradientNodeValue (N P : ℕ) (p : Fin 2 × (Fin 3 × Fin 3)) (a : Fin (N + 1))
    (b : Fin (P + 1)) : ℝ :=
  (B.partWeightedGradientTrig p).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P))

variable {n : ℕ}

/-- **The Gram matrix of the gradients of a family of stored odd fields is a node Gram
matrix.** For fields `F j` of one positive scale `s` and `N`, `P` with `2M + 6 < 2N`,
`2L + 1 ≤ P`, `∫ ∑_k ⟨∂_k v_i, ∂_k v_j⟩ = 4π s³ · nodeGramOf τ ω E i j`: the node Gram matrix of
the values `E` of the eighteen weighted derivative tables at the nodes, with the weights
`τ = quarterTrapezoidWeight N` and `ω = quarterSinWeight P`. -/
theorem integral_sum_inner_fderiv_eq_nodeGramOf (F : Fin n → CandidateCoefficients M L) {s : ℝ}
    (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    (hLP : 2 * L + 1 ≤ P) (i j : Fin n) :
    ∫ x, ∑ k : Fin 3, ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ =
      4 * Real.pi * s ^ 3 * nodeGramOf (fun a : Fin (N + 1) ↦ quarterTrapezoidWeight N a)
        (fun b : Fin (P + 1) ↦ quarterSinWeight P b)
        (fun j ↦ (F j).partGradientNodeValue N P) i j := by
  have h := (F i).integral_sum_inner_fderiv_pair_eq_nodes (F j)
    (by rw [hF i]; exact hs) (by rw [hF i, hF j]) hN hLP
  rw [hF i] at h
  rw [h, nodeGramOf, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← (F i).sum_partWeightedGradientTrig_mul (F j), mul_sum]
  rfl

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
