/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Chain
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Program
public import NavierStokes.Nonuniqueness.Determinant.FieldLaurent
public import NavierStokes.Nonuniqueness.Profile.ResidualAssembly
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Lines

/-!
# The exact node variables of the eigenpair residual

## Motivation

The certificate of (4.66) of arXiv:2509.25116v3 compares, at every node `(β, θ)`, the values of
a program with the three parts `a`, `p`, `b` of the residual table of the stored eigenpair. The
node formulas of `EigenResidual.NodeFormula` are polynomials in 53 variables. Which exact
numbers are these variables, and are the three parts the formulas at them, at every node?

## The idea

The variables of the profile, of the columns `l ≥ 1`, of the swirl and of the pressure are
values of tables: the tables, their derivatives and their quotients by `sin β`, `sin θ` and
`cos β`. The operator tables evaluate to polynomials in these values
(`CompactifiedTrig.eval_drift` and its neighbours), so the parts `b` and `p` are the formulas
after unfolding.

Column 0 has one angular mode: its tables are `f(β) cos θ`, `g(β) sin θ` and `0`, where `f`
and `g` are sums of `cos ((2m+1)β)` with column 0 of the radial array and of the overwritten
polar array. Its ten numbers are sums over the modes (`firstColumnSum`): `f`, `g`, their first
two derivatives, their quotients by `cos β`, and two origin quotients. The derivatives of the
tables are found by the uniqueness of a derivative. A quotient table is found where its divisor
is not zero and then at every point, because both sides are continuous and the divisor is not
zero on a dense set. So no node is excluded: the rows `β = 0` and `β = π/2` and the nodes
`θ = 0` are covered.

The angular Laplacian of column 0 has the numerators `-4 (f + g) cos θ`, `-2 (f + g) sin θ`
and `0`, divided by `sin β`. The program does not divide. It forms `q_f + q_g` with
`q_f sin β = f - f(0) cos ((2M+3)β)` and the same for `g`. The two agree because
`f(0) + g(0) = 0`: the polar overwrite of column 0 sums to minus the sum of the radial column
(`Eigenpair.firstPolarEvaluation_zero`).

## Main results

* `CompactifiedTrig.eval_angularLaplacianNumerator_of_axial` (scope: all tables of the class
  `OriginSupported`, all `β` at which they are `f cos θ`, `g sin θ`, `0`): the three numerators.
* `originQuotientMode`, with `originQuotientMode_mul_sin` and `oddCosineQuotient_mul_cos` (all
  `m`, `M`, `β`): the origin quotient of a mode of column 0, and the two quotient identities.
* `firstColumnSum`, `eigenExactVars` (all stored odd fields, all profiles, all `β`, `θ`): the
  53 exact node variables.
* `firstColumn_originQuotient_mul_sin` (all stored odd fields, all `β`):
  `(q_f + q_g) sin β = f + g`.
* `eval_firstResidualTrig`, `eval_neg_pressureGradientTrig`, `eval_laterResidualTrig` (all
  stored odd fields and profiles, every scale, every `λ`, all `β`, `θ`, all degrees that hold
  the tables): the three parts are `firstFormula`, `pressureFormula`, `laterFormula` at the
  exact variables.
* `eval_firstWeightedVelocityTrig`, `eval_laterWeightedVelocityTrig` (all stored odd fields,
  all `β`, `θ`): the two parts of the weighted velocity.
* `comboFormula_eigenExactVars` (scale `22`, stored eigenvalue), `massFormula_eigenExactVars`
  (all stored odd fields): the combinations that the hypotheses `hnode` of
  `integral_inner_rawResidual_le_of_rows` and `le_integral_inner_cartesianVelocity_of_rows`
  compare with the program values are `comboFormula` and `massFormula` at the exact variables.
* `eigenExactVars_profile` (all `t < 10`): the ten variables of the profile are those of
  `SpectralProfile.exactNodeVars`.

## Relations

This is the twin of `SpectralProfile.exactNodeVars` and
`SpectralProfile.eval_residualTrig_eq_residualFormula` (`Profile/ResidualAssembly.lean`) for
the linearized operator. The formulas are `firstFormula0` to `laterFormula2` of
`EigenResidual.NodeFormula`; the tables are `FiniteRank.OddCoefficients.residualTrig`,
`pressureGradientTrig` and `weightedVelocityTrig` of
`Eigenpair.CandidateCoefficients.firstColumn`, and
`Eigenpair.CandidateCoefficients.laterResidualTrig`, `laterVelocityTrig`. The values of the
operator tables are `CompactifiedTrig.eval_drift`, `eval_convection_zero`,
`eval_radialLaplacian`, `eval_angularLaplacian_zero`, `eval_pressureGradient_zero` and their
neighbours, and `CompactifiedTrig.eval_angularLaplacianNumerator_zero` to `_two`. The first
column is `f cos θ`, `g sin θ`, `0` by `FiniteRank.OddCoefficients.eval_radialTrig`,
`eval_polarTrig`, `eval_swirlTrig`, `FiniteRank.oddRadialEvaluation_zero_column` and
`FiniteRank.oddPolarCoefficients_first`. The quotients are
`TrigPoly2.eval_divCosβ_mul_cos` and
`CompactifiedTrig.OriginSupported.eval_divSinβOfCos_angularLaplacianNumerator`.
`EigenResidual.abs_comboFormula_sub_le` takes `comboFormula` at the exact variables; the ten
numbers of column 0 are those that `firstScalar` computes with `betaCoefCosO`,
`betaCoefDSinNegO`, `betaCoefDDCosNegO`, `betaCoefQO` and `betaCoefDCO`.

The functions of `β` of column 0 are level 8's `FiniteRank.cosMode`, `FiniteRank.cosModeDeriv`
and `Determinant.cosModeDeriv2`, with `FiniteRank.hasDerivAt_cosMode` and
`Determinant.hasDerivAt_cosModeDeriv`, and SymLean's `CAS.Analysis.oddCosineQuotient`, with
`cos_mul_oddCosineQuotient` and `contDiff_oddCosineQuotient`. Only `originQuotientMode` is new;
`originQuotientMode_mul_sin` is the case `k = 2m+1`, `N = 2M+3` of
`PDE.Analysis.sum_range_cosQuotientWeight_mul_sin`, in the closed form that `betaCoefQO`
stores. The staged `TrigPoly2.eval_dβ_eq_of_eval_eq_mul` and `eval_dθ_eq_of_eval_eq_mul`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/TrigPoly2Lines.lean`) are the forms
with one term, and with the product known on one line only, of
`FiniteRank.OddCoefficients.eval_dβ_of_eq_sum` and `eval_dθ_of_eq_sum`. For every odd field of
level 8, `Determinant.eval_dβ_dβ_velocityTrig_zero` and `Determinant.eval_numerator_zero` to
`_two` give the second derivatives and the numerators as sums over all columns;
`eval_angularLaplacianNumerator_of_axial` is the case of one angular mode, for any tables.

## What stays open

* That the 53 program variables `eigenProgramVars` are within stated errors of
  `eigenExactVars` is not proved here. For the November eigenpair it is
  `abs_eigenExact_sub_eigenVars_le` (`EigenResidual.NodeVars`), from the factor tables with the
  stored modes (`EigenResidual.FactorModes`, `FactorChain`) and the numbers of column 0
  (`EigenResidual.FirstScalars`).
* The three lemmas of the namespace `CompactifiedTrig` at the head of this module are general.
  They belong in `Profile/CompactifiedTrigOrigin.lean` of level 8, which is not edited.
  Whether the two staged derivative lemmas stay, or the first column is read off the sums over
  all columns of level 8 instead, is a choice that was not made here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ}

/-- The pressure gradient table of the zero pressure table has the value zero at every point,
in every component, for every scale and all degrees `Nβ ≥ Mβ + 2`, `Nθ ≥ Mθ`. -/
theorem eval_pressureGradient_zero_table (s : ℝ) (h₁ : Mβ + 2 ≤ Nβ) (h₂ : Mθ ≤ Nθ) (k : Fin 3)
    (β θ : ℝ) :
    (pressureGradient s (0 : TrigPoly2 Mβ Mθ ℝ) k : TrigPoly2 Nβ Nθ ℝ).eval β θ = 0 := by
  fin_cases k
  · change (pressureGradient s (0 : TrigPoly2 Mβ Mθ ℝ) 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 0
    rw [eval_pressureGradient_zero _ _ _ _ h₁ h₂, eval_dβ_zero_table, eval_zero]
    ring
  · change (pressureGradient s (0 : TrigPoly2 Mβ Mθ ℝ) 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 0
    rw [eval_pressureGradient_one _ _ _ _ h₂ (by omega), eval_dθ_zero_table, mul_zero]
  · exact eval_pressureGradient_two s _ β θ

/-- **The value of the origin angular Laplacian table before the division.** For all real
tables `U` of degree `Mβ ≥ 1` in `β`, every scale and all degrees `Nβ ≥ Mβ`, `Nθ ≥ Mθ + 1`,
component `k` of `originAngularLaplacian` is `s⁻² cos β` times the value of the quotient table
of the numerator, at every point. No support of `U` is used. -/
theorem eval_originAngularLaplacian (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ) (hM : 1 ≤ Mβ)
    (h₁ : Mβ ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) (k : Fin 3) (β θ : ℝ) :
    (originAngularLaplacian s U k : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      1 / s ^ 2 * (Real.cos β * (divSinβOfCos (angularLaplacianNumerator U k)).eval β θ) := by
  rw [originAngularLaplacian, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_cosβ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

/-- **The numerators of the angular Laplacian of one angular mode.** Let `U` be tables of the
class `OriginSupported` and `β` a point where they are `f cos θ`, `g sin θ` and `0` for all
`θ`. Then the three numerators are `-4 (f + g) cos θ`, `-2 (f + g) sin θ` and `0` at `(β, θ)`.
The quotients by `sin θ` are the constants `-f`, `g` and `0`, so their `θ` derivatives vanish.
`OriginSupported.numerators_eq_zero_of_endpoint` is the case `g = -f`. -/
theorem eval_angularLaplacianNumerator_of_axial {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    (hU : OriginSupported U) {β f g : ℝ} (h0 : ∀ θ, (U 0).eval β θ = f * Real.cos θ)
    (h1 : ∀ θ, (U 1).eval β θ = g * Real.sin θ) (h2 : ∀ θ, (U 2).eval β θ = 0) (θ : ℝ) :
    (angularLaplacianNumerator U 0).eval β θ = -4 * (f + g) * Real.cos θ ∧
      (angularLaplacianNumerator U 1).eval β θ = -2 * (f + g) * Real.sin θ ∧
      (angularLaplacianNumerator U 2).eval β θ = 0 := by
  have hd0 : ∀ t, (U 0).dθ.eval β t = -f * Real.sin t := fun t ↦ by
    rw [eval_dθ_eq_of_eval_eq_mul (G := Real.cos) h0 (Real.hasDerivAt_cos t)]
    ring
  have hX1 : ∀ t, (radialDθDivSinθ U).eval β t = -f :=
    eval_eq_of_mul_sin_θ hU.eval_radialDθDivSinθ_mul_sin hd0
  have hX2 : ∀ t, (polarDivSinθ U).eval β t = g :=
    eval_eq_of_mul_sin_θ hU.eval_polarDivSinθ_mul_sin h1
  have hX3 : ∀ t, (swirlDivSinθ U).eval β t = 0 :=
    eval_eq_of_mul_sin_θ hU.eval_swirlDivSinθ_mul_sin fun t ↦ by rw [h2 t, zero_mul]
  have hX1θ := eval_dθ_eq_zero_of_const hX1
  have hX2θ := eval_dθ_eq_zero_of_const hX2
  have hX2θθ := eval_dθ_eq_zero_of_const hX2θ
  have hX3θ := eval_dθ_eq_zero_of_const hX3
  have hX3θθ := eval_dθ_eq_zero_of_const hX3θ
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_angularLaplacianNumerator_zero, hX1, hX1θ, hX2, hX2θ, h0]
    ring
  · rw [eval_angularLaplacianNumerator_one, hX2, hX2θ, hX2θθ, hd0]
    ring
  · rw [eval_angularLaplacianNumerator_two, hX3, hX3θ, hX3θθ]
    ring

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.SpectralProfile.CompactifiedTrig
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients oddRadialEvaluation_zero_column
  oddPolarCoefficients_first oddPolarCoefficients_zero cosMode cosModeDeriv hasDerivAt_cosMode)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 hasDerivAt_cosModeDeriv)
open NavierStokes.Nonuniqueness.Exact.Numerics (eigenResidualTable linearizedResidualTable)
open CAS.Analysis (oddCosineQuotient cos_mul_oddCosineQuotient contDiff_oddCosineQuotient)

/-! ### The functions of `β` of column 0 -/

/-- SymLean's `oddCosineQuotient m`, the cosine polynomial that extends
`cos ((2m+1)β) / cos β`, times `cos β` is `cosMode m β`, for every `m` and every `β`. This is
`CAS.Analysis.cos_mul_oddCosineQuotient` with the factors in the order of a quotient table. -/
theorem oddCosineQuotient_mul_cos (m : ℕ) (β : ℝ) :
    oddCosineQuotient m β * Real.cos β = cosMode m β := by
  rw [mul_comm, cos_mul_oddCosineQuotient, cosMode]

/-- The quotient of `cos ((2m+1)β) - cos ((2M+3)β)` by `sin β`, as a sine polynomial:
`2 ∑_{m < i ≤ M+1} sin (2iβ)`, the number that `betaCoefQO` stores. -/
def originQuotientMode (M m : ℕ) (β : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M + 1 - m), 2 * evenSineMode (m + i) β

/-- `originQuotientMode M m β · sin β = cos ((2m+1)β) - cos ((2M+3)β)`, for every `m ≤ M + 1`
and every `β`. The sum telescopes: `2 sin ((2k+2)β) sin β = cos ((2k+1)β) - cos ((2k+3)β)`. -/
theorem originQuotientMode_mul_sin {M m : ℕ} (hm : m ≤ M + 1) (β : ℝ) :
    originQuotientMode M m β * Real.sin β = cosMode m β - cosMode (M + 1) β := by
  have key : ∀ k : ℕ, 2 * evenSineMode k β * Real.sin β =
      cosMode k β - cosMode (k + 1) β := fun k ↦ by
    have e1 : (2 * (k : ℝ) + 1) * β = (2 * (k : ℝ) + 2) * β - β := by ring
    have e2 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * β = (2 * (k : ℝ) + 2) * β + β := by
      push_cast
      ring
    rw [cosMode, cosMode, evenSineMode, e1, e2, Real.cos_sub, Real.cos_add]
    ring
  have hM : m + (M + 1 - m) = M + 1 := Nat.add_sub_of_le hm
  have h := Finset.sum_range_sub' (fun i ↦ cosMode (m + i) β) (M + 1 - m)
  simp only [add_zero, hM] at h
  rw [originQuotientMode, Finset.sum_mul, ← h]
  exact Finset.sum_congr rfl fun i _ ↦ key (m + i)

/-- Every `originQuotientMode M m` is continuous. -/
theorem continuous_originQuotientMode (M m : ℕ) : Continuous (originQuotientMode M m) := by
  change Continuous fun β : ℝ ↦
    ∑ i ∈ Finset.range (M + 1 - m), 2 * Real.sin ((2 * ((m + i : ℕ) : ℝ) + 2) * β)
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-! ### Sums over column 0 -/

variable {M L N K Nβ Nθ : ℕ}

/-- The combination `∑_m c m 0 · φ_m(β)` of column 0 of an array `c` with `n` rows with the
functions `φ_m`. The sum over `l` keeps the column `l = 0`; it is zero if there is no column. -/
def firstColumnSum {n : ℕ} (c : Fin n → Fin L → ℝ) (φ : ℕ → ℝ → ℝ) (β : ℝ) : ℝ :=
  ∑ l : Fin L, if l.val = 0 then ∑ m : Fin n, c m l * φ m β else 0

/-- A sum over column 0 times a number `x` is the sum with the functions `ψ`, if
`φ_m(β) x = ψ_m(β)` for every row `m`. For all arrays. -/
theorem firstColumnSum_mul {n : ℕ} (c : Fin n → Fin L → ℝ) {φ ψ : ℕ → ℝ → ℝ} {β x : ℝ}
    (h : ∀ m : Fin n, φ m β * x = ψ m β) : firstColumnSum c φ β * x = firstColumnSum c ψ β := by
  unfold firstColumnSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · rw [ite_eq_left hl, ite_eq_left hl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, h m]
  · rw [ite_eq_right hl, ite_eq_right hl, zero_mul]

/-- A sum over column 0 has the derivative that is the sum with the derivatives of the
functions, at every `β`. For all arrays and all functions with derivatives `φ'`. -/
theorem hasDerivAt_firstColumnSum {n : ℕ} (c : Fin n → Fin L → ℝ) {φ φ' : ℕ → ℝ → ℝ}
    (h : ∀ m b, HasDerivAt (φ m) (φ' m b) b) (β : ℝ) :
    HasDerivAt (firstColumnSum c φ) (firstColumnSum c φ' β) β := by
  have key : ∀ l : Fin L,
      HasDerivAt (fun b ↦ if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0)
        (if l.val = 0 then ∑ m : Fin n, c m l * φ' m β else 0) β := fun l ↦ by
    by_cases hl : l.val = 0
    · have e : (fun b ↦ if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0) =
          fun b ↦ ∑ m : Fin n, c m l * φ m b := funext fun b ↦ ite_eq_left hl
      rw [e, ite_eq_left hl]
      exact HasDerivAt.fun_sum fun m _ ↦ (h m β).const_mul (c m l)
    · have e : (fun b ↦ if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0) =
          fun _ ↦ (0 : ℝ) := funext fun b ↦ ite_eq_right hl
      rw [e, ite_eq_right hl]
      exact hasDerivAt_const β (0 : ℝ)
  change HasDerivAt (fun b ↦ ∑ l : Fin L, if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0)
    (∑ l : Fin L, if l.val = 0 then ∑ m : Fin n, c m l * φ' m β else 0) β
  exact HasDerivAt.fun_sum fun l _ ↦ key l

/-- A sum over column 0 with continuous functions is continuous in `β`. For all arrays. -/
theorem continuous_firstColumnSum {n : ℕ} (c : Fin n → Fin L → ℝ) {φ : ℕ → ℝ → ℝ}
    (h : ∀ m, Continuous (φ m)) : Continuous (firstColumnSum c φ) := by
  have key : ∀ l : Fin L,
      Continuous fun b ↦ if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0 := fun l ↦ by
    by_cases hl : l.val = 0
    · have h1 : Continuous fun b ↦ ∑ m : Fin n, c m l * φ m b :=
        continuous_finsetSum _ fun m _ ↦ continuous_const.mul (h m)
      exact h1.congr fun b ↦ (ite_eq_left hl).symm
    · exact (continuous_const (y := (0 : ℝ))).congr fun b ↦ (ite_eq_right hl).symm
  change Continuous fun b ↦ ∑ l : Fin L, if l.val = 0 then ∑ m : Fin n, c m l * φ m b else 0
  exact continuous_finsetSum _ fun l _ ↦ key l

variable (B : Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The exact node variables -/

/-- **The exact node variables** of a stored odd field `B` and a profile `A` at `(β, θ)`, in
the numbering of `EigenResidual.NodeFormula`.

* `0` to `3`: `sin β`, `cos β`, `sin θ`, `cos θ`.
* `4` to `13`, the profile: the values, the `β` derivatives and the `θ` derivatives of its
  three velocity tables, and its swirl table divided by `sin θ`.
* `14` to `39`, the columns `l ≥ 1` and the swirl of `B`, with `V = B.laterVelocityTrig`: for
  `V 0` the value, two `β` derivatives, the `θ` derivative, the quotient by `sin β` and its
  `θ` derivative, and `∂_θ V 0 / (sin β sin θ)` with its `θ` derivative; for `V 1` the value,
  two `β` derivatives, the `θ` derivative, and `V 1 / (sin β sin θ)` with two `θ`
  derivatives; for `V 2` the value, two `β` derivatives, the `θ` derivative, the quotient by
  `sin θ`, and `V 2 / (sin β sin θ)` with two `θ` derivatives; then the three quotients by
  `cos β`.
* `40` to `49`, column 0, with `a` column 0 of the radial array and `b` column 0 of the
  overwritten polar array: `f = ∑ a_m cos ((2m+1)β)`, `f'`, `f''`, `g = ∑ b_m cos ((2m+1)β)`,
  `g'`, `g''` (`cosMode`, `cosModeDeriv`, `cosModeDeriv2`), the origin quotients `q_f`, `q_g`
  (`originQuotientMode`), and `f / cos β`, `g / cos β` (`CAS.Analysis.oddCosineQuotient`).
* `50` to `52`, the stored pressure: its table, its `β` derivative and its `θ` derivative.

Every other index gives `0`. -/
def eigenExactVars (β θ : ℝ) : ℕ → ℝ :=
  fun v ↦ [Real.sin β, Real.cos β, Real.sin θ, Real.cos θ,
    (A.velocityTrig 0).eval β θ, (A.velocityTrig 0).dβ.eval β θ,
    (A.velocityTrig 0).dθ.eval β θ,
    (A.velocityTrig 1).eval β θ, (A.velocityTrig 1).dβ.eval β θ,
    (A.velocityTrig 1).dθ.eval β θ,
    (A.velocityTrig 2).eval β θ, (A.velocityTrig 2).dβ.eval β θ,
    (A.velocityTrig 2).dθ.eval β θ,
    (swirlDivSinθ A.velocityTrig).eval β θ,
    (B.laterVelocityTrig 0).eval β θ, (B.laterVelocityTrig 0).dβ.eval β θ,
    (B.laterVelocityTrig 0).dβ.dβ.eval β θ, (B.laterVelocityTrig 0).dθ.eval β θ,
    (divSinβ (B.laterVelocityTrig 0)).eval β θ,
    (divSinβ (B.laterVelocityTrig 0)).dθ.eval β θ,
    (radialDθDivSinβθ B.laterVelocityTrig).eval β θ,
    (radialDθDivSinβθ B.laterVelocityTrig).dθ.eval β θ,
    (B.laterVelocityTrig 1).eval β θ, (B.laterVelocityTrig 1).dβ.eval β θ,
    (B.laterVelocityTrig 1).dβ.dβ.eval β θ, (B.laterVelocityTrig 1).dθ.eval β θ,
    (polarDivSinβθ B.laterVelocityTrig).eval β θ,
    (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ,
    (polarDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ,
    (B.laterVelocityTrig 2).eval β θ, (B.laterVelocityTrig 2).dβ.eval β θ,
    (B.laterVelocityTrig 2).dβ.dβ.eval β θ, (B.laterVelocityTrig 2).dθ.eval β θ,
    (swirlDivSinθ B.laterVelocityTrig).eval β θ,
    (swirlDivSinβθ B.laterVelocityTrig).eval β θ,
    (swirlDivSinβθ B.laterVelocityTrig).dθ.eval β θ,
    (swirlDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ,
    (divCosβ (B.laterVelocityTrig 0)).eval β θ, (divCosβ (B.laterVelocityTrig 1)).eval β θ,
    (divCosβ (B.laterVelocityTrig 2)).eval β θ,
    firstColumnSum B.radial cosMode β,
    firstColumnSum B.radial cosModeDeriv β,
    firstColumnSum B.radial cosModeDeriv2 β,
    firstColumnSum B.overwrittenPolar cosMode β,
    firstColumnSum B.overwrittenPolar cosModeDeriv β,
    firstColumnSum B.overwrittenPolar cosModeDeriv2 β,
    firstColumnSum B.radial (originQuotientMode M) β,
    firstColumnSum B.overwrittenPolar (originQuotientMode M) β,
    firstColumnSum B.radial oddCosineQuotient β,
    firstColumnSum B.overwrittenPolar oddCosineQuotient β,
    B.firstColumn.pressureTrig.eval β θ, B.firstColumn.pressureTrig.dβ.eval β θ,
    B.firstColumn.pressureTrig.dθ.eval β θ].getD v 0

/-- The ten variables of the profile are those of level 8's `exactNodeVars` of the profile:
the variable `t + 4` is the factor `profileFactor t` of the 26 factors of (4.65), for
`t < 10`. -/
theorem eigenExactVars_profile (β θ : ℝ) {t : ℕ} (ht : t < 10) :
    eigenExactVars B A β θ (t + 4) = exactNodeVars A β θ (profileFactor t + 4) := by
  interval_cases t <;>
    simp only [eigenExactVars, exactNodeVars, profileFactor, Nat.reduceAdd,
      List.getD_cons_zero, List.getD_cons_succ]

/-- The three components of the velocity part of column 0 as one function of the component:
`firstFormula0`, `firstFormula1`, `firstFormula2`. -/
def firstFormula (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : Fin 3 → ℝ :=
  ![firstFormula0 κ₁ κ₂ lam y, firstFormula1 κ₁ κ₂ lam y, firstFormula2 κ₁ κ₂ lam y]

/-- The three components of the pressure part as one function of the component:
`pressureFormula0`, `pressureFormula1` and `0`. -/
def pressureFormula (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : Fin 3 → ℝ :=
  ![pressureFormula0 κ₁ κ₂ lam y, pressureFormula1 κ₁ κ₂ lam y, 0]

/-- The three components of the part of the columns `l ≥ 1` and of the swirl as one function
of the component: `laterFormula0`, `laterFormula1`, `laterFormula2`. -/
def laterFormula (κ₁ κ₂ lam : ℝ) (y : ℕ → ℝ) : Fin 3 → ℝ :=
  ![laterFormula0 κ₁ κ₂ lam y, laterFormula1 κ₁ κ₂ lam y, laterFormula2 κ₁ κ₂ lam y]

/-! ### The origin quotients of column 0 -/

/-- **The origin quotients of column 0 add up to `(f + g) / sin β`**, in the form without a
division: `(q_f + q_g) sin β = f + g`, for every stored odd field and every `β`. Each quotient
times `sin β` is the sum of `cos ((2m+1)β) - cos ((2M+3)β)`, and the two multiples of
`cos ((2M+3)β)` cancel: the overwritten polar column 0 sums to minus the sum of the radial
column 0 (`Eigenpair.firstPolarEvaluation_zero`). -/
theorem firstColumn_originQuotient_mul_sin (β : ℝ) :
    (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.sin β =
      firstColumnSum B.radial cosMode β +
        firstColumnSum B.overwrittenPolar cosMode β := by
  unfold firstColumnSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    have hp := firstPolarEvaluation_zero (fun k ↦ B.radial k l) l hl
    rw [radialEvaluation_zero, ite_eq_left hl] at hp
    have hsum : ∑ m : Fin (M + 1), B.overwrittenPolar m l = -∑ m : Fin M, B.radial m l := hp
    have e1 : (∑ m : Fin M, B.radial m l * originQuotientMode M m β) * Real.sin β =
        ∑ m : Fin M, B.radial m l * cosMode m β -
          (∑ m : Fin M, B.radial m l) * cosMode (M + 1) β := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, originQuotientMode_mul_sin (by omega)]
      ring
    have e2 : (∑ m : Fin (M + 1), B.overwrittenPolar m l * originQuotientMode M m β) *
          Real.sin β =
        ∑ m : Fin (M + 1), B.overwrittenPolar m l * cosMode m β -
          (∑ m : Fin (M + 1), B.overwrittenPolar m l) * cosMode (M + 1) β := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc, originQuotientMode_mul_sin (by omega)]
      ring
    rw [add_mul, e1, e2, hsum]
    ring
  · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, ite_eq_right hl]
    ring

/-! ### The tables of column 0 -/

/-- The radial table of column 0 is `f(β) cos θ`, at every point: the first column of level 8
with the radial array of `B` evaluates the cosines `cos ((2m+1)β)` and `P_1(cos θ) = cos θ`. -/
theorem eval_firstVelocityTrig_zero (β θ : ℝ) :
    (B.firstColumn.velocityTrig 0).eval β θ =
      firstColumnSum B.radial cosMode β * Real.cos θ := by
  rw [OddCoefficients.velocityTrig, Matrix.cons_val_zero, OddCoefficients.eval_radialTrig,
    OddCoefficients.radialComponent, firstColumnSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · have hcol : (fun m ↦ B.firstColumn.radial m l) = fun m ↦ B.radial m l := by
      funext m
      simp [Eigenpair.CandidateCoefficients.firstColumn, hl]
    rw [hcol, ite_eq_left hl, hl, oddRadialEvaluation_zero_column, firstScalarAngularBasis l hl]
    simp [radialEvaluation, radialMode, oddCosineMode, cosMode]
  · have hcol : (fun m ↦ B.firstColumn.radial m l) = 0 := by
      funext m
      simp [Eigenpair.CandidateCoefficients.firstColumn, hl]
    rw [hcol, ite_eq_right hl, _root_.map_zero, zero_mul, zero_mul]

/-- The polar table of column 0 is `g(β) sin θ`, at every point: on the first column the
overwrite of level 8 is the overwrite of the stored layout
(`FiniteRank.oddPolarCoefficients_first`), and `-∂_θ P_1(cos θ) = sin θ`. -/
theorem eval_firstVelocityTrig_one (β θ : ℝ) :
    (B.firstColumn.velocityTrig 1).eval β θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ := by
  rw [OddCoefficients.velocityTrig, Matrix.cons_val_one, Matrix.cons_val_zero,
    OddCoefficients.eval_polarTrig, OddCoefficients.polarComponent, firstColumnSum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hl : l.val = 0
  · have hr : (fun k ↦ B.firstColumn.radial k l) = fun k ↦ B.radial k l := by
      funext k
      simp [Eigenpair.CandidateCoefficients.firstColumn, hl]
    have hcol : (fun m ↦ B.firstColumn.polar m l) = fun m ↦ B.overwrittenPolar m l := by
      funext m
      rw [OddCoefficients.polar, hr, oddPolarCoefficients_first _ l hl,
        Eigenpair.CandidateCoefficients.overwrittenPolar]
    rw [hcol, ite_eq_left hl, hl, oddRadialEvaluation_zero_column, firstPolarAngularBasis l hl]
    simp [radialEvaluation, radialMode, oddCosineMode, cosMode]
  · have hr : (fun k ↦ B.firstColumn.radial k l) = 0 := by
      funext k
      simp [Eigenpair.CandidateCoefficients.firstColumn, hl]
    have hcol : (fun m ↦ B.firstColumn.polar m l) = 0 := by
      funext m
      rw [OddCoefficients.polar, hr, oddPolarCoefficients_zero]
    rw [hcol, ite_eq_right hl, _root_.map_zero, zero_mul, zero_mul]

/-- The swirl table of column 0 is zero at every point: the first column has no swirl. -/
theorem eval_firstVelocityTrig_two (β θ : ℝ) : (B.firstColumn.velocityTrig 2).eval β θ = 0 := by
  rw [OddCoefficients.velocityTrig]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [OddCoefficients.eval_swirlTrig, OddCoefficients.swirlComponent]
  simp [Eigenpair.CandidateCoefficients.firstColumn]

/-- The `β` derivative of the radial table of column 0 is `f'(β) cos θ`, at every point. -/
theorem eval_dβ_firstVelocityTrig_zero (β θ : ℝ) :
    (B.firstColumn.velocityTrig 0).dβ.eval β θ =
      firstColumnSum B.radial cosModeDeriv β * Real.cos θ :=
  eval_dβ_eq_of_eval_eq_mul (F := firstColumnSum B.radial cosMode)
    (fun b ↦ eval_firstVelocityTrig_zero B b θ)
    (hasDerivAt_firstColumnSum B.radial (φ := cosMode) (φ' := cosModeDeriv)
      (fun m b ↦ hasDerivAt_cosMode m b) β)

/-- The second `β` derivative of the radial table of column 0 is `f''(β) cos θ`, at every
point. -/
theorem eval_dβ_dβ_firstVelocityTrig_zero (β θ : ℝ) :
    (B.firstColumn.velocityTrig 0).dβ.dβ.eval β θ =
      firstColumnSum B.radial cosModeDeriv2 β * Real.cos θ :=
  eval_dβ_eq_of_eval_eq_mul (F := firstColumnSum B.radial cosModeDeriv)
    (fun b ↦ eval_dβ_firstVelocityTrig_zero B b θ)
    (hasDerivAt_firstColumnSum B.radial (φ := cosModeDeriv) (φ' := cosModeDeriv2)
      (fun m b ↦ hasDerivAt_cosModeDeriv m b) β)

/-- The `θ` derivative of the radial table of column 0 is `-f(β) sin θ`, at every point. -/
theorem eval_dθ_firstVelocityTrig_zero (β θ : ℝ) :
    (B.firstColumn.velocityTrig 0).dθ.eval β θ =
      firstColumnSum B.radial cosMode β * -Real.sin θ :=
  eval_dθ_eq_of_eval_eq_mul (G := Real.cos) (fun t ↦ eval_firstVelocityTrig_zero B β t)
    (Real.hasDerivAt_cos θ)

/-- The `β` derivative of the polar table of column 0 is `g'(β) sin θ`, at every point. -/
theorem eval_dβ_firstVelocityTrig_one (β θ : ℝ) :
    (B.firstColumn.velocityTrig 1).dβ.eval β θ =
      firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ :=
  eval_dβ_eq_of_eval_eq_mul (F := firstColumnSum B.overwrittenPolar cosMode)
    (fun b ↦ eval_firstVelocityTrig_one B b θ)
    (hasDerivAt_firstColumnSum B.overwrittenPolar (φ := cosMode)
      (φ' := cosModeDeriv) (fun m b ↦ hasDerivAt_cosMode m b) β)

/-- The second `β` derivative of the polar table of column 0 is `g''(β) sin θ`, at every
point. -/
theorem eval_dβ_dβ_firstVelocityTrig_one (β θ : ℝ) :
    (B.firstColumn.velocityTrig 1).dβ.dβ.eval β θ =
      firstColumnSum B.overwrittenPolar cosModeDeriv2 β * Real.sin θ :=
  eval_dβ_eq_of_eval_eq_mul (F := firstColumnSum B.overwrittenPolar cosModeDeriv)
    (fun b ↦ eval_dβ_firstVelocityTrig_one B b θ)
    (hasDerivAt_firstColumnSum B.overwrittenPolar (φ := cosModeDeriv)
      (φ' := cosModeDeriv2) (fun m b ↦ hasDerivAt_cosModeDeriv m b) β)

/-- The `θ` derivative of the polar table of column 0 is `g(β) cos θ`, at every point. -/
theorem eval_dθ_firstVelocityTrig_one (β θ : ℝ) :
    (B.firstColumn.velocityTrig 1).dθ.eval β θ =
      firstColumnSum B.overwrittenPolar cosMode β * Real.cos θ :=
  eval_dθ_eq_of_eval_eq_mul (G := Real.sin) (fun t ↦ eval_firstVelocityTrig_one B β t)
    (Real.hasDerivAt_sin θ)

/-- The `β` derivative of the swirl table of column 0 is zero at every point. -/
theorem eval_dβ_firstVelocityTrig_two (β θ : ℝ) :
    (B.firstColumn.velocityTrig 2).dβ.eval β θ = 0 :=
  eval_dβ_eq_zero_of_const (fun b ↦ eval_firstVelocityTrig_two B b θ) β

/-- The second `β` derivative of the swirl table of column 0 is zero at every point. -/
theorem eval_dβ_dβ_firstVelocityTrig_two (β θ : ℝ) :
    (B.firstColumn.velocityTrig 2).dβ.dβ.eval β θ = 0 :=
  eval_dβ_eq_zero_of_const (fun b ↦ eval_dβ_firstVelocityTrig_two B b θ) β

/-- The `θ` derivative of the swirl table of column 0 is zero at every point. -/
theorem eval_dθ_firstVelocityTrig_two (β θ : ℝ) :
    (B.firstColumn.velocityTrig 2).dθ.eval β θ = 0 :=
  eval_dθ_eq_zero_of_const (fun t ↦ eval_firstVelocityTrig_two B β t) θ

/-- The swirl table of column 0 divided by `sin θ` is zero at every point, also where
`sin θ = 0`. -/
theorem eval_swirlDivSinθ_firstVelocityTrig (β θ : ℝ) :
    (swirlDivSinθ B.firstColumn.velocityTrig).eval β θ = 0 :=
  eval_eq_of_mul_sin_θ B.firstColumn.velocityTrig_originSupported.eval_swirlDivSinθ_mul_sin
    (fun t ↦ by rw [eval_firstVelocityTrig_two, zero_mul]) θ

/-- The radial table of column 0 divided by `cos β` is `(f / cos β)(β) cos θ` at every point,
also where `cos β = 0`. The quotient table times `cos β` is the table
(`TrigPoly2.eval_divCosβ_mul_cos`), the sum of `oddCosineQuotient` times `cos β` is `f`, and
both sides are continuous in `β`. -/
theorem eval_divCosβ_firstVelocityTrig_zero (β θ : ℝ) :
    (divCosβ (B.firstColumn.velocityTrig 0)).eval β θ =
      firstColumnSum B.radial oddCosineQuotient β * Real.cos θ := by
  have hc : Continuous fun b ↦ firstColumnSum B.radial oddCosineQuotient b * Real.cos θ :=
    (continuous_firstColumnSum B.radial (φ := oddCosineQuotient)
      fun m ↦ (contDiff_oddCosineQuotient m).continuous).mul continuous_const
  have h : ∀ b, (divCosβ (B.firstColumn.velocityTrig 0)).eval b θ * Real.cos b =
      firstColumnSum B.radial oddCosineQuotient b * Real.cos θ * Real.cos b := fun b ↦ by
    rw [eval_divCosβ_mul_cos _ (B.firstColumn.velocityTrig_coeff_of_even 0),
      eval_firstVelocityTrig_zero,
      ← firstColumnSum_mul B.radial (φ := oddCosineQuotient) (ψ := cosMode) (β := b)
        (x := Real.cos b) fun m ↦ oddCosineQuotient_mul_cos m b]
    ring
  exact eval_eq_of_mul_eq_mul dense_cos_ne_zero hc h β

/-- The polar table of column 0 divided by `cos β` is `(g / cos β)(β) sin θ` at every point,
also where `cos β = 0`. -/
theorem eval_divCosβ_firstVelocityTrig_one (β θ : ℝ) :
    (divCosβ (B.firstColumn.velocityTrig 1)).eval β θ =
      firstColumnSum B.overwrittenPolar oddCosineQuotient β * Real.sin θ := by
  have hc : Continuous fun b ↦
      firstColumnSum B.overwrittenPolar oddCosineQuotient b * Real.sin θ :=
    (continuous_firstColumnSum B.overwrittenPolar (φ := oddCosineQuotient)
      fun m ↦ (contDiff_oddCosineQuotient m).continuous).mul continuous_const
  have h : ∀ b, (divCosβ (B.firstColumn.velocityTrig 1)).eval b θ * Real.cos b =
      firstColumnSum B.overwrittenPolar oddCosineQuotient b * Real.sin θ * Real.cos b :=
    fun b ↦ by
      rw [eval_divCosβ_mul_cos _ (B.firstColumn.velocityTrig_coeff_of_even 1),
        eval_firstVelocityTrig_one,
        ← firstColumnSum_mul B.overwrittenPolar (φ := oddCosineQuotient) (ψ := cosMode)
          (β := b) (x := Real.cos b) fun m ↦ oddCosineQuotient_mul_cos m b]
      ring
  exact eval_eq_of_mul_eq_mul dense_cos_ne_zero hc h β

/-- The swirl table of column 0 divided by `cos β` is zero at every point. -/
theorem eval_divCosβ_firstVelocityTrig_two (β θ : ℝ) :
    (divCosβ (B.firstColumn.velocityTrig 2)).eval β θ = 0 := by
  have h : ∀ b, (divCosβ (B.firstColumn.velocityTrig 2)).eval b θ * Real.cos b =
      0 * Real.cos b := fun b ↦ by
    rw [eval_divCosβ_mul_cos _ (B.firstColumn.velocityTrig_coeff_of_even 2),
      eval_firstVelocityTrig_two, zero_mul]
  exact eval_eq_of_mul_eq_mul (F := fun _ ↦ (0 : ℝ)) dense_cos_ne_zero continuous_const h β

/-- The three numerators of the angular Laplacian of column 0 at every point:
`-4 (f + g) cos θ`, `-2 (f + g) sin θ` and `0`. -/
theorem eval_angularLaplacianNumerator_firstVelocityTrig (β θ : ℝ) :
    (angularLaplacianNumerator B.firstColumn.velocityTrig 0).eval β θ =
        -4 * (firstColumnSum B.radial cosMode β +
          firstColumnSum B.overwrittenPolar cosMode β) * Real.cos θ ∧
      (angularLaplacianNumerator B.firstColumn.velocityTrig 1).eval β θ =
        -2 * (firstColumnSum B.radial cosMode β +
          firstColumnSum B.overwrittenPolar cosMode β) * Real.sin θ ∧
      (angularLaplacianNumerator B.firstColumn.velocityTrig 2).eval β θ = 0 :=
  eval_angularLaplacianNumerator_of_axial B.firstColumn.velocityTrig_originSupported
    (fun t ↦ eval_firstVelocityTrig_zero B β t) (fun t ↦ eval_firstVelocityTrig_one B β t)
    (fun t ↦ eval_firstVelocityTrig_two B β t) θ

/-- **The origin quotient of column 0, radial component**: the numerator of the angular
Laplacian divided by `sin β` is `-4 (q_f + q_g) cos θ` at every point, also where
`sin β = 0`. -/
theorem eval_divSinβOfCos_firstNumerator_zero (β θ : ℝ) :
    (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 0)).eval β θ =
      -4 * (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos θ := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have hc : Continuous fun b ↦ -4 * (firstColumnSum B.radial (originQuotientMode M) b +
      firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * Real.cos θ :=
    (continuous_const.mul
      ((continuous_firstColumnSum B.radial (continuous_originQuotientMode M)).add
        (continuous_firstColumnSum B.overwrittenPolar (continuous_originQuotientMode M)))).mul
      continuous_const
  have h : ∀ b,
      (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 0)).eval b θ *
          Real.sin b =
        -4 * (firstColumnSum B.radial (originQuotientMode M) b +
          firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * Real.cos θ *
          Real.sin b := fun b ↦ by
    rw [hU.eval_divSinβOfCos_angularLaplacianNumerator 0 b θ,
      (eval_angularLaplacianNumerator_firstVelocityTrig B b θ).1]
    linear_combination (4 * Real.cos θ) * firstColumn_originQuotient_mul_sin B b
  exact eval_eq_of_mul_eq_mul dense_sin_ne_zero hc h β

/-- **The origin quotient of column 0, polar component**: the numerator of the angular
Laplacian divided by `sin β` is `-2 (q_f + q_g) sin θ` at every point, also where
`sin β = 0`. -/
theorem eval_divSinβOfCos_firstNumerator_one (β θ : ℝ) :
    (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 1)).eval β θ =
      -2 * (firstColumnSum B.radial (originQuotientMode M) β +
        firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.sin θ := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have hc : Continuous fun b ↦ -2 * (firstColumnSum B.radial (originQuotientMode M) b +
      firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * Real.sin θ :=
    (continuous_const.mul
      ((continuous_firstColumnSum B.radial (continuous_originQuotientMode M)).add
        (continuous_firstColumnSum B.overwrittenPolar (continuous_originQuotientMode M)))).mul
      continuous_const
  have h : ∀ b,
      (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 1)).eval b θ *
          Real.sin b =
        -2 * (firstColumnSum B.radial (originQuotientMode M) b +
          firstColumnSum B.overwrittenPolar (originQuotientMode M) b) * Real.sin θ *
          Real.sin b := fun b ↦ by
    rw [hU.eval_divSinβOfCos_angularLaplacianNumerator 1 b θ,
      (eval_angularLaplacianNumerator_firstVelocityTrig B b θ).2.1]
    linear_combination (2 * Real.sin θ) * firstColumn_originQuotient_mul_sin B b
  exact eval_eq_of_mul_eq_mul dense_sin_ne_zero hc h β

/-- The origin quotient of column 0, azimuthal component: zero at every point. -/
theorem eval_divSinβOfCos_firstNumerator_two (β θ : ℝ) :
    (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 2)).eval β θ = 0 := by
  have hU := B.firstColumn.velocityTrig_originSupported
  have h : ∀ b,
      (divSinβOfCos (angularLaplacianNumerator B.firstColumn.velocityTrig 2)).eval b θ *
          Real.sin b = 0 * Real.sin b := fun b ↦ by
    rw [hU.eval_divSinβOfCos_angularLaplacianNumerator 2 b θ,
      (eval_angularLaplacianNumerator_firstVelocityTrig B b θ).2.2, zero_mul]
  exact eval_eq_of_mul_eq_mul (F := fun _ ↦ (0 : ℝ)) dense_sin_ne_zero continuous_const h β

/-! ### The velocity part of column 0 -/

/-- **The radial component of the velocity part of column 0 is `firstFormula0`** at the exact
node variables, with `κ₁ = 1/s`, `κ₂ = 1/s²` for the scale `s` of `B`: for every stored odd
field, every profile, every `λ`, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`. The degrees are used to evaluate the resized operator
tables. Nothing is assumed about `sin β`, `cos β` or `sin θ`. -/
theorem eval_firstResidualTrig_zero (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.firstColumn.residualTrig A lam 0 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      firstFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [OddCoefficients.residualTrig, eval_add, eval_sub, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, Eigenpair.CandidateCoefficients.firstColumn_scale]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_zero _ _ _ _ _ (by omega) (by omega),
    eval_convection_zero _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_originAngularLaplacian _ _ (by omega) (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    eval_firstVelocityTrig_zero B, eval_dβ_firstVelocityTrig_zero B,
    eval_dβ_dβ_firstVelocityTrig_zero B, eval_dθ_firstVelocityTrig_zero B,
    eval_firstVelocityTrig_one B, eval_firstVelocityTrig_two B,
    eval_divSinβOfCos_firstNumerator_zero B, eval_divCosβ_firstVelocityTrig_zero B]
  unfold firstFormula0 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The polar component of the velocity part of column 0 is `firstFormula1`** at the exact
node variables, under the hypotheses of `eval_firstResidualTrig_zero`. -/
theorem eval_firstResidualTrig_one (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.firstColumn.residualTrig A lam 0 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      firstFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [OddCoefficients.residualTrig, eval_add, eval_sub, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, Eigenpair.CandidateCoefficients.firstColumn_scale]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_one _ _ _ _ _ (by omega) (by omega),
    eval_convection_one _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_originAngularLaplacian _ _ (by omega) (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    eval_firstVelocityTrig_one B, eval_dβ_firstVelocityTrig_one B,
    eval_dβ_dβ_firstVelocityTrig_one B, eval_dθ_firstVelocityTrig_one B,
    eval_firstVelocityTrig_zero B, eval_firstVelocityTrig_two B,
    eval_swirlDivSinθ_firstVelocityTrig B, eval_divSinβOfCos_firstNumerator_one B,
    eval_divCosβ_firstVelocityTrig_one B]
  unfold firstFormula1 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The azimuthal component of the velocity part of column 0 is `firstFormula2`** at the
exact node variables, under the hypotheses of `eval_firstResidualTrig_zero`. Column 0 has no
swirl, so only the two transport terms remain. -/
theorem eval_firstResidualTrig_two (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.firstColumn.residualTrig A lam 0 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      firstFormula2 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [OddCoefficients.residualTrig, eval_add, eval_sub, eval_smul,
    Algebra.algebraMap_self, RingHom.id_apply, Eigenpair.CandidateCoefficients.firstColumn_scale]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_two _ _ _ _ _ (by omega) (by omega),
    eval_convection_two _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_originAngularLaplacian _ _ (by omega) (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    eval_firstVelocityTrig_two B, eval_dβ_firstVelocityTrig_two B,
    eval_dβ_dβ_firstVelocityTrig_two B, eval_dθ_firstVelocityTrig_two B,
    eval_firstVelocityTrig_zero B, eval_firstVelocityTrig_one B,
    eval_swirlDivSinθ_firstVelocityTrig B, eval_divSinβOfCos_firstNumerator_two B,
    eval_divCosβ_firstVelocityTrig_two B]
  unfold firstFormula2 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The velocity part of column 0 is `firstFormula` at the exact node variables.** For every
stored odd field `B` of scale `s`, every profile `A`, every `λ`, every `(β, θ)`, every
component `c` and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`:
`(B.firstColumn.residualTrig A λ 0 c)(β, θ) = firstFormula (1/s) (1/s²) λ (exact variables) c`.
The scale is any real number. -/
theorem eval_firstResidualTrig (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) (c : Fin 3) :
    (B.firstColumn.residualTrig A lam 0 c : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      firstFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c := by
  fin_cases c
  · exact eval_firstResidualTrig_zero B A lam h₁ h₂ β θ
  · exact eval_firstResidualTrig_one B A lam h₁ h₂ β θ
  · exact eval_firstResidualTrig_two B A lam h₁ h₂ β θ

/-! ### The pressure part -/

/-- **The pressure part is `pressureFormula` at the exact node variables.** For every stored
odd field `B` of scale `s`, every profile `A`, every number `lam`, every `(β, θ)`, every
component `c` and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: minus the pressure
gradient table of the first column at `(β, θ)` is
`pressureFormula (1/s) (1/s²) lam (exact variables) c`. Only `Nβ ≥ 2M + 5` and `Nθ ≥ 2L` are
used. -/
theorem eval_neg_pressureGradientTrig (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) (c : Fin 3) :
    -(B.firstColumn.pressureGradientTrig c : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      pressureFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c := by
  have e0 : -(B.firstColumn.pressureGradientTrig 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      pressureFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
    rw [OddCoefficients.pressureGradientTrig,
      eval_pressureGradient_zero _ _ _ _ (by omega) (by omega)]
    unfold pressureFormula0 eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rfl
  have e1 : -(B.firstColumn.pressureGradientTrig 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      pressureFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
    rw [OddCoefficients.pressureGradientTrig,
      eval_pressureGradient_one _ _ _ _ (by omega) (by omega)]
    unfold pressureFormula1 eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rfl
  have e2 : -(B.firstColumn.pressureGradientTrig 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 0 := by
    rw [OddCoefficients.pressureGradientTrig, eval_pressureGradient_two, neg_zero]
  fin_cases c
  · exact e0
  · exact e1
  · exact e2

/-! ### The part of the later columns -/

/-- **The radial component of the part of the later columns is `laterFormula0`** at the exact
node variables, with `κ₁ = 1/s`, `κ₂ = 1/s²` for the scale `s` of `B`: for every stored odd
field, every profile, every `λ`, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`. -/
theorem eval_laterResidualTrig_zero (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.laterResidualTrig A lam 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      laterFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [Eigenpair.CandidateCoefficients.laterResidualTrig, eigenResidualTable,
    linearizedResidualTable, eval_add, eval_sub, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_zero _ _ _ _ _ (by omega) (by omega),
    eval_convection_zero _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_zero _ _ _ _ (by omega) (by omega),
    eval_pressureGradient_zero_table _ (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  unfold laterFormula0 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The polar component of the part of the later columns is `laterFormula1`** at the exact
node variables, under the hypotheses of `eval_laterResidualTrig_zero`. -/
theorem eval_laterResidualTrig_one (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.laterResidualTrig A lam 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      laterFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [Eigenpair.CandidateCoefficients.laterResidualTrig, eigenResidualTable,
    linearizedResidualTable, eval_add, eval_sub, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_one _ _ _ _ _ (by omega) (by omega),
    eval_convection_one _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_one _ _ _ _ (by omega) (by omega),
    eval_pressureGradient_zero_table _ (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  unfold laterFormula1 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The azimuthal component of the part of the later columns is `laterFormula2`** at the
exact node variables, under the hypotheses of `eval_laterResidualTrig_zero`. -/
theorem eval_laterResidualTrig_two (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    (B.laterResidualTrig A lam 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      laterFormula2 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) := by
  simp only [Eigenpair.CandidateCoefficients.laterResidualTrig, eigenResidualTable,
    linearizedResidualTable, eval_add, eval_sub, eval_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [eval_drift _ _ _ (by omega) (by omega),
    eval_convection_two _ _ _ _ _ (by omega) (by omega),
    eval_convection_two _ _ _ _ _ (by omega) (by omega),
    eval_radialLaplacian _ _ _ _ (by omega) (by omega),
    eval_angularLaplacian_two _ _ _ _ (by omega) (by omega),
    eval_pressureGradient_zero_table _ (by omega) (by omega),
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  unfold laterFormula2 eigenExactVars
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The part of the later columns is `laterFormula` at the exact node variables.** For every
stored odd field `B` of scale `s`, every profile `A`, every `λ`, every `(β, θ)`, every
component `c` and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`:
`(B.laterResidualTrig A λ c)(β, θ) = laterFormula (1/s) (1/s²) λ (exact variables) c`. -/
theorem eval_laterResidualTrig (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) (c : Fin 3) :
    (B.laterResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      laterFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c := by
  fin_cases c
  · exact eval_laterResidualTrig_zero B A lam h₁ h₂ β θ
  · exact eval_laterResidualTrig_one B A lam h₁ h₂ β θ
  · exact eval_laterResidualTrig_two B A lam h₁ h₂ β θ

/-! ### The weighted velocity -/

/-- **The weighted velocity of column 0 at the exact node variables.** For every stored odd
field, every `(β, θ)` and every component: `sin β (f / cos β) cos θ`, `sin β (g / cos β) sin θ`
and `0`, which are `y 0 (y 48 y 3)`, `y 0 (y 49 y 2)` and `0` at the exact variables `y`. These
are the expressions of `massFormula`. Nothing is assumed about `cos β`. -/
theorem eval_firstWeightedVelocityTrig (β θ : ℝ) (c : Fin 3) :
    (B.firstColumn.weightedVelocityTrig c).eval β θ =
      ![eigenExactVars B A β θ 0 * (eigenExactVars B A β θ 48 * eigenExactVars B A β θ 3),
        eigenExactVars B A β θ 0 * (eigenExactVars B A β θ 49 * eigenExactVars B A β θ 2),
        0] c := by
  have e0 : (B.firstColumn.weightedVelocityTrig 0).eval β θ =
      eigenExactVars B A β θ 0 * (eigenExactVars B A β θ 48 * eigenExactVars B A β θ 3) := by
    rw [OddCoefficients.weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul,
      eval_sinβ, eval_divCosβ_firstVelocityTrig_zero B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  have e1 : (B.firstColumn.weightedVelocityTrig 1).eval β θ =
      eigenExactVars B A β θ 0 * (eigenExactVars B A β θ 49 * eigenExactVars B A β θ 2) := by
    rw [OddCoefficients.weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul,
      eval_sinβ, eval_divCosβ_firstVelocityTrig_one B]
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  have e2 : (B.firstColumn.weightedVelocityTrig 2).eval β θ = 0 := by
    rw [OddCoefficients.weightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul,
      eval_sinβ, eval_divCosβ_firstVelocityTrig_two B, mul_zero]
  fin_cases c
  · exact e0
  · exact e1
  · exact e2

/-- **The weighted velocity of the later columns at the exact node variables.** For every
stored odd field, every `(β, θ)` and every component `c`: `sin β` times the quotient by `cos β`
of the table of the later columns, which is `y 0 · y (37 + c)` at the exact variables `y`. -/
theorem eval_laterWeightedVelocityTrig (β θ : ℝ) (c : Fin 3) :
    ((sinβ.mul (divCosβ (B.laterVelocityTrig c))).resize :
        TrigPoly2 (2 * M + 3) (2 * L) ℝ).eval β θ =
      ![eigenExactVars B A β θ 0 * eigenExactVars B A β θ 37,
        eigenExactVars B A β θ 0 * eigenExactVars B A β θ 38,
        eigenExactVars B A β θ 0 * eigenExactVars B A β θ 39] c := by
  rw [eval_resize (by omega) (by omega), eval_mul, eval_sinβ]
  fin_cases c
  · change Real.sin β * (divCosβ (B.laterVelocityTrig 0)).eval β θ =
      eigenExactVars B A β θ 0 * eigenExactVars B A β θ 37
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  · change Real.sin β * (divCosβ (B.laterVelocityTrig 1)).eval β θ =
      eigenExactVars B A β θ 0 * eigenExactVars B A β θ 38
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]
  · change Real.sin β * (divCosβ (B.laterVelocityTrig 2)).eval β θ =
      eigenExactVars B A β θ 0 * eigenExactVars B A β θ 39
    unfold eigenExactVars
    simp only [List.getD_cons_zero, List.getD_cons_succ]

/-! ### The combinations of the chain -/

/-- **The sign combinations of the residual are `comboFormula` at the exact node variables.**
For a stored odd field `B` of scale `22`, every profile `A`, the stored eigenvalue
`-4077108353970909 / 2^55`, both signs, every `(β, θ)`, every component `c` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: the combination `±a ± p + b` of the three parts of
the residual table at `(β, θ)` is `comboFormula na np (exact variables) c`. This is the exact
side of the hypothesis `hnode` of `integral_inner_rawResidual_le_of_rows`. The scale `22` is
used only to read `1/s` and `1/s²` as `1/22` and `1/484`. -/
theorem comboFormula_eigenExactVars (hs : B.scale = 22)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (na np : Bool)
    (β θ : ℝ) (c : Fin 3) :
    cond na (-1) 1 *
          (B.firstColumn.residualTrig A (-4077108353970909 / 2 ^ 55) 0 c :
            TrigPoly2 Nβ Nθ ℝ).eval β θ +
        cond np (-1) 1 * -(B.firstColumn.pressureGradientTrig c : TrigPoly2 Nβ Nθ ℝ).eval β θ +
        (B.laterResidualTrig A (-4077108353970909 / 2 ^ 55) c : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      comboFormula na np (eigenExactVars B A β θ) c := by
  have e1 : (1 : ℝ) / B.scale = 1 / 22 := by rw [hs]
  have e2 : (1 : ℝ) / B.scale ^ 2 = 1 / 484 := by
    rw [hs]
    norm_num
  rw [eval_firstResidualTrig B A _ h₁ h₂ β θ c,
    eval_neg_pressureGradientTrig B A (-4077108353970909 / 2 ^ 55) h₁ h₂ β θ c,
    eval_laterResidualTrig B A _ h₁ h₂ β θ c, e1, e2]
  generalize eigenExactVars B A β θ = y
  fin_cases c
  · rfl
  · rfl
  · change cond na (-1) 1 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
        cond np (-1) 1 * 0 +
        laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y =
      cond na (-1) 1 * firstFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y +
        laterFormula2 (1 / 22) (1 / 484) (-4077108353970909 / 2 ^ 55) y
    ring

/-- **The sign combinations of the weighted velocity are `massFormula` at the exact node
variables.** For every stored odd field `B`, every profile `A` (it enters only through the
variables that the mass does not use), both signs, every `(β, θ)` and every component `c`:
`±w v₀ + w v₁` at `(β, θ)` is `massFormula neg (exact variables) c`. This is the exact side of
the hypothesis `hnode` of `le_integral_inner_cartesianVelocity_of_rows`. -/
theorem massFormula_eigenExactVars (neg : Bool) (β θ : ℝ) (c : Fin 3) :
    cond neg (-1) 1 * (B.firstColumn.weightedVelocityTrig c).eval β θ +
        ((sinβ.mul (divCosβ (B.laterVelocityTrig c))).resize :
          TrigPoly2 (2 * M + 3) (2 * L) ℝ).eval β θ =
      massFormula neg (eigenExactVars B A β θ) c := by
  rw [eval_firstWeightedVelocityTrig B A β θ c, eval_laterWeightedVelocityTrig B A β θ c]
  generalize eigenExactVars B A β θ = y
  fin_cases c
  · change cond neg (-1) 1 * (y 0 * (y 48 * y 3)) + y 0 * y 37 =
      y 0 * (cond neg (-1) 1 * (y 48 * y 3) + y 37)
    ring
  · change cond neg (-1) 1 * (y 0 * (y 49 * y 2)) + y 0 * y 38 =
      y 0 * (cond neg (-1) 1 * (y 49 * y 2) + y 38)
    ring
  · change cond neg (-1) 1 * 0 + y 0 * y 39 = y 0 * y 39
    ring

end NavierStokes.Nonuniqueness.Exact.EigenResidual
