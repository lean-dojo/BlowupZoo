/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientSplit

/-!
# The weighted derivative tables of a stored odd field as sums over the spherical columns

## Motivation

The Gram matrix `D i j = ∫ ∑_k ⟨∂_k Φ_i, ∂_k Φ_j⟩` of the gradients of the 25 stored odd inverse
fields is behind (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43).
`Exact/Candidates/OddGradientSplit.lean` writes it as a node sum of eighteen weighted derivative
tables. A kernel program works column by column. Which numbers of a row in `β` and which fixed
functions of `θ` make up each of the eighteen tables?

## The idea

A velocity table of a part of the field is a sum over the columns `l` of a column sum in `β`
(`columnValue`) times an angular part in `θ` (`columnAngular`), with the mask of the part
(`ColumnSums.eval_part_velocityTrig`). The nine weighted derivative tables of a part are given
by seven formulas in the velocity tables and their derivatives: the radial column is
`s⁻¹ sin β (cos β ∂_β U_i - sin β U_i)`, and the entries with `1/r` are `s⁻¹` times
`∂_θ U_0 - U_1`, `-U_2`, `∂_θ U_1 + U_0`, `∂_θ U_2`, `-cos θ U_2 / sin θ` and
`U_0 + cos θ U_1 / sin θ`. The derivative of a table is the derivative of its value, so the
`β`-derivative falls on the column sums and the `θ`-derivative on the angular parts. Hence each
table is a sum over the columns of a number of the row times a fixed function of `θ`: the row
numbers are `gradRadialRow` for the radial column and `gradQuotientRow` for the entries with
`1/r`, and the functions of `θ` are `S_l`, `T_l`, `T_l'`, `sin((2l+2)θ)`, `(2l+2) cos((2l+2)θ)`
and their products with `cos θ`. The entries with `1/r` carry no factor `cos β`: the weight
`sin β / cos² β` cancels it. The two entries with `cot θ` are stated times `sin θ`, at all `θ`;
with a continuous quotient of the angular parts by `sin θ` they hold without that factor,
because two continuous functions that agree where `sin θ ≠ 0` are equal.

## Main results

* `CompactifiedTrig.WeightedGradientForms` (definition): the seven formulas for tables `W` of
  velocity tables `U` and a scale `s`. `Supported.weightedGradientForms` (scope: all supported
  real tables) and `FiniteRank.OddCoefficients.weightedGradientForms` (all odd fields of level
  8): the two layouts have them. With `Supported.eval_weightedGradient_zero_two`, `_two_one`,
  `_one_two_mul_sin` and `OddCoefficients.eval_weightedGradientTrig_one_two_mul_sin`,
  `_two_two_mul_sin` (all `β`, `θ`).
* `TrigPoly2.eval_eq_of_mul_eq_mul_θ` (all real tables, all weights that are not zero on a dense
  set): a table from its product with a function of `θ`.
* `Eigenpair.GradientColumnForms` (definition): the nine tables as sums over the columns, for a
  mask `m` and row numbers `R`, `Q`. `gradientColumnForms_of_columns` (all tables with the seven
  formulas whose velocity tables are sums over the columns with differentiable column sums, all
  `β`, `θ`). `GradientColumnForms.one_two`, `GradientColumnForms.two_two` (all continuous
  quotients of the angular parts by `sin θ`, all `θ`): the two entries with `cot θ`.
* `Eigenpair.CandidateCoefficients.columnSlope`, `gradRadialRow`, `gradQuotientRow`
  (definitions), `hasDerivAt_columnValue_columnSlope` (all stored odd fields, all components,
  columns and `β`), `columnSlope_pi_div_two` (all components), `gradRadialRow_zero_eq` (all
  columns, all `β`): the numbers of a row.
* `Eigenpair.CandidateCoefficients.partGradientColumnForms` (all stored odd fields, both parts,
  all `β`, `θ`): the eighteen tables `partWeightedGradientTrig` as sums over the columns.
* `Eigenpair.GradientColumnForms.add`, `partMask_zero_add_partMask_one`,
  `CandidateCoefficients.gradientColumnForms` (all stored odd fields, all `β`, `θ`): the nine
  tables `weightedGradientTrig` of the whole field as sums over all columns, with the mask `1`.

## Relations

Uses `weightedGradient`, `eval_weightedGradient_col_zero`,
`Supported.eval_weightedGradient_zero_one`, `_one_one`, `_two_two_mul_sin`,
`partWeightedGradientTrig`, `laterWeightedGradientTrig`
(`Exact/Candidates/OddGradientSplit.lean`), level 8's `OddCoefficients.eval_weightedGradientTrig_*`
and `eval_polarFluxNumerator_velocityTrig` (`Profile/FiniteRank/Odd/NodeFormulas.lean`),
`OriginSupported.eval_divSinβOfCos_swirl`, `_polarFluxNumerator`, `coeff_cos_θ_divSinβOfCos`
(`Profile/CompactifiedTrigOrigin.lean`), `OddCoefficients.eval_dβ_of_eq_sum`, `eval_dθ_of_eq_sum`
(`Profile/FiniteRank/Odd/RowForms.lean`), `eval_part_velocityTrig`, `hasDerivAt_columnValue`,
`hasDerivAt_evenSineMode` (`Exact/OddFields/ColumnSums.lean`), `hasDerivAt_radialEvaluation`,
`modal_divergence_eq_zero` (`Profile/Eigenpair/RadialReconstruction.lean`), and PDEAtlas's
`TrigPoly2.eval_dθ_mul_sin_β`, `eval_divSinθ_mul_sin`, `dense_sin_ne_zero`. The mass twin is
`Exact/OddFields/ColumnSums.lean`. `exists_eval_laterWeightedGradientTrig`
(`OddGradientSplit.lean`) gives four of the lines for the later part with coefficients that are
not named. `differentiableAt_columnValue` there is `hasDerivAt_columnValue_columnSlope` without
the value of the derivative. `Exact/OddFields/GradientColumnQuotients.lean` uses
`GradientColumnForms.one_two`, `two_two`, `partGradientColumnForms` and `gradientColumnForms`.

## What stays open

The quotients of `T_l` and of `sin((2l+2)θ)` by `sin θ` are hypotheses of
`GradientColumnForms.one_two` and `two_two`; no quotient is defined here
(`GradientColumnQuotients.lean` takes them from `GradientAngularGram.lean`). The statement for
the whole field keeps the factor `1` of the mask in each term. Nothing is evaluated or enclosed.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ}

/-- **A table from its product with a function of `θ`.** Let `w` be a function that is not zero
on a dense set and `F` a continuous function. If a real table `q` has
`q(β, t) w(t) = F(t) w(t)` for every `t`, on the line of a fixed `β`, then `q(β, θ) = F(θ)` for
every `θ`, also where `w` vanishes: both sides are continuous in `θ`. It is the twin in `θ` of
`eval_eq_of_mul_eq_mul`. -/
theorem eval_eq_of_mul_eq_mul_θ {q : TrigPoly2 Mβ Mθ ℝ} {w F : ℝ → ℝ}
    (hw : Dense {x : ℝ | w x ≠ 0}) (hF : Continuous F) {β : ℝ}
    (h : ∀ t, q.eval β t * w t = F t * w t) (θ : ℝ) : q.eval β θ = F θ :=
  congrFun (Continuous.ext_on hw (q.continuous_eval_θ β) hF
    fun t (ht : w t ≠ 0) ↦ mul_right_cancel₀ ht (h t)) θ

end PDE.Analysis.TrigPoly2

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ}

/-! ### The seven formulas of the weighted derivative tables -/

/-- **The seven formulas of the nine weighted derivative tables** `W` of velocity tables `U`
with the scale `s`: the radial column, the five entries with `1/r` that have no `cot θ`, and
the two entries with `cot θ` times `sin θ`. All hold at every `β`, `θ`. -/
structure WeightedGradientForms (s : ℝ) (U : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (W : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ) : Prop where
  /-- The radial column: `W_i0 = s⁻¹ sin β (cos β ∂_β U_i - sin β U_i)`. -/
  col_zero : ∀ (i : Fin 3) (β θ : ℝ), (W i 0).eval β θ = 1 / s * (Real.sin β *
    (Real.cos β * (U i).dβ.eval β θ - Real.sin β * (U i).eval β θ))
  /-- `W_01 = s⁻¹ (∂_θ U_0 - U_1)`. -/
  zero_one : ∀ β θ : ℝ, (W 0 1).eval β θ = 1 / s * ((U 0).dθ.eval β θ - (U 1).eval β θ)
  /-- `W_02 = -s⁻¹ U_2`. -/
  zero_two : ∀ β θ : ℝ, (W 0 2).eval β θ = -(1 / s) * (U 2).eval β θ
  /-- `W_11 = s⁻¹ (∂_θ U_1 + U_0)`. -/
  one_one : ∀ β θ : ℝ, (W 1 1).eval β θ = 1 / s * ((U 1).dθ.eval β θ + (U 0).eval β θ)
  /-- `W_21 = s⁻¹ ∂_θ U_2`. -/
  two_one : ∀ β θ : ℝ, (W 2 1).eval β θ = 1 / s * (U 2).dθ.eval β θ
  /-- `W_12 sin θ = -s⁻¹ cos θ U_2`. -/
  one_two_mul_sin : ∀ β θ : ℝ,
    (W 1 2).eval β θ * Real.sin θ = -(1 / s) * (Real.cos θ * (U 2).eval β θ)
  /-- `W_22 sin θ = s⁻¹ (sin θ U_0 + cos θ U_1)`. -/
  two_two_mul_sin : ∀ β θ : ℝ, (W 2 2).eval β θ * Real.sin θ =
    1 / s * (Real.sin θ * (U 0).eval β θ + Real.cos θ * (U 1).eval β θ)

namespace Supported

variable {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The entry `(r, φ)` of the weighted derivative table** of supported tables is `-s⁻¹ U_2`,
at all `β`, `θ`: the factor `sin β` cancels the quotient by `sin β`. -/
theorem eval_weightedGradient_zero_two (hU : Supported U) (s β θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 0 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ = -(1 / s) * (U 2).eval β θ := by
  have hW : (weightedGradient s U 0 2 : TrigPoly2 Nβ Nθ ℝ) = -(1 / s) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul (divSinβ (U 2))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    ← hU.eval_divSinβ_mul_sin 2 β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The entry `(φ, θ)` of the weighted derivative table** of supported tables is
`s⁻¹ ∂_θ U_2`, at all `β`, `θ`. -/
theorem eval_weightedGradient_two_one (hU : Supported U) (s β θ : ℝ) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 2 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ = 1 / s * (U 2).dθ.eval β θ := by
  have hW : (weightedGradient s U 2 1 : TrigPoly2 Nβ Nθ ℝ) = (1 / s) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul (divSinβ (U 2)).dθ).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    ← eval_dθ_mul_sin_β (hU.eval_divSinβ_mul_sin 2) β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The entry `(θ, φ)` of the weighted derivative table** of supported tables, times `sin θ`,
is `-s⁻¹ cos θ U_2`, at all `β`, `θ`: no division by `sin θ` is left. -/
theorem eval_weightedGradient_one_two_mul_sin (hU : Supported U) (s β θ : ℝ)
    (h₁ : Mβ + 3 ≤ Nβ) (h₂ : Mθ + 1 ≤ Nθ) :
    (weightedGradient s U 1 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ * Real.sin θ =
      -(1 / s) * (Real.cos θ * (U 2).eval β θ) := by
  have hW : (weightedGradient s U 1 2 : TrigPoly2 Nβ Nθ ℝ) = -(1 / s) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul
        ((cosθ : TrigPoly2 0 1 ℝ).mul (swirlDivSinβθ U))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_mul, eval_sinβ,
    eval_cosθ, ← hU.eval_divSinβ_mul_sin 2 β θ, ← hU.eval_swirlDivSinβθ_mul_sin β θ]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The weighted gradient of supported tables has the seven formulas**, for every scale and
all target degrees at least `(Mβ + 3, Mθ + 1)`. -/
theorem weightedGradientForms (hU : Supported U) (s : ℝ) (h₁ : Mβ + 3 ≤ Nβ)
    (h₂ : Mθ + 1 ≤ Nθ) :
    WeightedGradientForms s U (weightedGradient s U : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ) where
  col_zero i β θ := eval_weightedGradient_col_zero s U β θ h₁ h₂ i
  zero_one β θ := hU.eval_weightedGradient_zero_one s β θ h₁ h₂
  zero_two β θ := hU.eval_weightedGradient_zero_two s β θ h₁ h₂
  one_one β θ := hU.eval_weightedGradient_one_one s β θ h₁ h₂
  two_one β θ := hU.eval_weightedGradient_two_one s β θ h₁ h₂
  one_two_mul_sin β θ := hU.eval_weightedGradient_one_two_mul_sin s β θ h₁ h₂
  two_two_mul_sin β θ := hU.eval_weightedGradient_two_two_mul_sin s β θ h₁ h₂

end Supported

end NavierStokes.SpectralProfile.CompactifiedTrig

namespace NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile.CompactifiedTrig (polarFluxNumerator OriginSupported
  WeightedGradientForms)

variable {M L : ℕ} (B : OddCoefficients M L)

/-- **The entry `(θ, φ)` of the weighted derivative table of an odd field of level 8**, times
`sin θ`, is `-s⁻¹ cos θ U_2`, at all `β`, `θ`. Level 8 states it divided by `sin θ`, where
`sin θ ≠ 0` (`eval_weightedGradientTrig_one_two`). -/
theorem eval_weightedGradientTrig_one_two_mul_sin (β θ : ℝ) :
    (B.weightedGradientTrig 1 2).eval β θ * Real.sin θ =
      -(1 / B.scale) * (Real.cos θ * (B.velocityTrig 2).eval β θ) := by
  have hU := B.velocityTrig_originSupported
  have hq := hU.eval_divSinβOfCos_swirl β θ
  have hd := eval_divSinθ_mul_sin _
    (OriginSupported.coeff_cos_θ_divSinβOfCos hU.swirl_coeff_cos_θ) β θ
  have hW : B.weightedGradientTrig 1 2 = -(1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul ((cosθ : TrigPoly2 0 1 ℝ).mul
        (TrigPoly2.divSinθ (divSinβOfCos (B.velocityTrig 2))))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_mul, eval_sinβ,
    eval_cosθ, ← hq, ← hd]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The entry `(φ, φ)` of the weighted derivative table of an odd field of level 8**, times
`sin θ`, is `s⁻¹ (sin θ U_0 + cos θ U_1)`, at all `β`, `θ`. Level 8 states it divided by
`sin θ`, where `sin θ ≠ 0` (`eval_weightedGradientTrig_two_two`). -/
theorem eval_weightedGradientTrig_two_two_mul_sin (β θ : ℝ) :
    (B.weightedGradientTrig 2 2).eval β θ * Real.sin θ =
      1 / B.scale * (Real.sin θ * (B.velocityTrig 0).eval β θ +
        Real.cos θ * (B.velocityTrig 1).eval β θ) := by
  have hU := B.velocityTrig_originSupported
  have hq := hU.eval_divSinβOfCos_polarFluxNumerator β θ
  have hd := eval_divSinθ_mul_sin _
    (OriginSupported.coeff_cos_θ_divSinβOfCos hU.coeff_cos_θ_polarFluxNumerator) β θ
  have hW : B.weightedGradientTrig 2 2 = (1 / B.scale) •
      ((sinβ : TrigPoly2 1 0 ℝ).mul
        (TrigPoly2.divSinθ (divSinβOfCos (polarFluxNumerator B.velocityTrig)))).resize := rfl
  rw [hW, eval_smul, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    ← B.eval_polarFluxNumerator_velocityTrig β θ, ← hq, ← hd]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- **The weighted derivative tables of an odd field of level 8 have the seven formulas**: five
are level 8's `eval_weightedGradientTrig_col_zero`, `_zero_one`, `_zero_two`, `_one_one`,
`_two_one`, and the two with `cot θ` are the statements above. -/
theorem weightedGradientForms :
    WeightedGradientForms B.scale B.velocityTrig B.weightedGradientTrig where
  col_zero i β θ := B.eval_weightedGradientTrig_col_zero β θ i
  zero_one β θ := B.eval_weightedGradientTrig_zero_one β θ
  zero_two β θ := B.eval_weightedGradientTrig_zero_two β θ
  one_one β θ := B.eval_weightedGradientTrig_one_one β θ
  two_one β θ := B.eval_weightedGradientTrig_two_one β θ
  one_two_mul_sin β θ := B.eval_weightedGradientTrig_one_two_mul_sin β θ
  two_two_mul_sin β θ := B.eval_weightedGradientTrig_two_two_mul_sin β θ

end NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile.CompactifiedTrig (WeightedGradientForms)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients)

variable {Mβ Mθ Nβ Nθ L : ℕ}

/-! ### The nine tables as sums over the columns -/

/-- **The nine weighted derivative tables as sums over the columns**, at `(β, θ)`, for tables
`W`, a mask `m c l` of the columns of component `c`, the numbers `R c l` of the radial column
and the numbers `Q c l` of the entries with `1/r`. With `S_l`, `T_l` the scalar and the polar
angular basis and `sin((2l+2)θ)` the swirl mode. The two entries with `cot θ` are stated times
`sin θ`. -/
structure GradientColumnForms (L : ℕ) (W : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ)
    (m R Q : Fin 3 → Fin L → ℝ) (β θ : ℝ) : Prop where
  /-- `(r, r)`: `∑ R_0 S_l`. -/
  zero_zero : (W 0 0).eval β θ = ∑ l : Fin L, m 0 l * R 0 l * scalarAngularBasis L l θ
  /-- `(θ, r)`: `∑ R_1 T_l`. -/
  one_zero : (W 1 0).eval β θ = ∑ l : Fin L, m 1 l * R 1 l * polarAngularBasis L l θ
  /-- `(φ, r)`: `∑ R_2 sin((2l+2)θ)`. -/
  two_zero : (W 2 0).eval β θ = ∑ l : Fin L, m 2 l * R 2 l * evenSineMode l θ
  /-- `(r, θ)`: `-∑ (Q_0 + Q_1) T_l`. -/
  zero_one : (W 0 1).eval β θ =
    -∑ l : Fin L, (m 0 l * Q 0 l + m 1 l * Q 1 l) * polarAngularBasis L l θ
  /-- `(θ, θ)`: `∑ (Q_1 T_l' + Q_0 S_l)`. -/
  one_one : (W 1 1).eval β θ = ∑ l : Fin L,
    (m 1 l * Q 1 l * deriv (polarAngularBasis L l) θ + m 0 l * Q 0 l * scalarAngularBasis L l θ)
  /-- `(φ, θ)`: `∑ Q_2 (2l+2) cos((2l+2)θ)`. -/
  two_one : (W 2 1).eval β θ = ∑ l : Fin L,
    m 2 l * Q 2 l * ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ))
  /-- `(r, φ)`: `-∑ Q_2 sin((2l+2)θ)`. -/
  zero_two : (W 0 2).eval β θ = -∑ l : Fin L, m 2 l * Q 2 l * evenSineMode l θ
  /-- `(θ, φ)` times `sin θ`: `-∑ Q_2 sin((2l+2)θ) cos θ`. -/
  one_two_mul_sin : (W 1 2).eval β θ * Real.sin θ =
    -∑ l : Fin L, m 2 l * Q 2 l * (evenSineMode l θ * Real.cos θ)
  /-- `(φ, φ)` times `sin θ`: `∑ (Q_0 S_l sin θ + Q_1 T_l cos θ)`. -/
  two_two_mul_sin : (W 2 2).eval β θ * Real.sin θ = ∑ l : Fin L,
    (m 0 l * Q 0 l * (scalarAngularBasis L l θ * Real.sin θ) +
      m 1 l * Q 1 l * (polarAngularBasis L l θ * Real.cos θ))

/-- **Tables with the seven formulas whose velocity tables are sums over the columns are sums
over the columns.** Let `W` have the seven formulas for `U` and `s`, and let
`U_c (β, θ) = ∑ m_cl X_cl(β) A_cl(θ)` with the angular parts `A = columnAngular` and column sums
`X_cl` of derivative `X'_cl`. Then at every `(β, θ)` the nine tables are the sums of
`GradientColumnForms` with the row numbers `R = s⁻¹ sin β (cos β X' - sin β X)` and
`Q = s⁻¹ X`. The `β`-derivative of a table falls on the column sums and the `θ`-derivative on
the angular parts, because a derivative on a line is unique. -/
theorem gradientColumnForms_of_columns {s : ℝ} {U : Fin 3 → TrigPoly2 Mβ Mθ ℝ}
    {W : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ} (hW : WeightedGradientForms s U W)
    (m : Fin 3 → Fin L → ℝ) (X X' : Fin 3 → Fin L → ℝ → ℝ)
    (hU : ∀ (c : Fin 3) (β θ : ℝ),
      (U c).eval β θ = ∑ l : Fin L, m c l * X c l β * columnAngular L c l θ)
    (hX : ∀ (c : Fin 3) (l : Fin L) (β : ℝ), HasDerivAt (X c l) (X' c l β) β) (β θ : ℝ) :
    GradientColumnForms L W m
      (fun c l ↦ 1 / s * (Real.sin β * (Real.cos β * X' c l β - Real.sin β * X c l β)))
      (fun c l ↦ 1 / s * X c l β) β θ := by
  have hU0 : ∀ t τ : ℝ, (U 0).eval t τ =
      ∑ l : Fin L, m 0 l * X 0 l t * scalarAngularBasis L l τ := hU 0
  have hU1 : ∀ t τ : ℝ, (U 1).eval t τ =
      ∑ l : Fin L, m 1 l * X 1 l t * polarAngularBasis L l τ := hU 1
  have hU2 : ∀ t τ : ℝ, (U 2).eval t τ =
      ∑ l : Fin L, m 2 l * X 2 l t * evenSineMode l τ := hU 2
  have hcol : ∀ (c : Fin 3) (A : Fin L → ℝ → ℝ),
      (∀ t τ : ℝ, (U c).eval t τ = ∑ l : Fin L, m c l * X c l t * A l τ) →
      (W c 0).eval β θ = ∑ l : Fin L, m c l * (1 / s * (Real.sin β *
        (Real.cos β * X' c l β - Real.sin β * X c l β))) * A l θ := fun c A h ↦ by
    have hd : (U c).dβ.eval β θ = ∑ l : Fin L, m c l * X' c l β * A l θ :=
      OddCoefficients.eval_dβ_of_eq_sum (univ : Finset (Fin L)) (U c)
        (fun l t ↦ m c l * X c l t) (fun l t ↦ m c l * X' c l t) A h
        (fun l t ↦ (hX c l t).const_mul (m c l)) β θ
    rw [hW.col_zero c β θ, hd, h β θ, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have ht0 : (U 0).dθ.eval β θ =
      ∑ l : Fin L, m 0 l * X 0 l β * -polarAngularBasis L l θ :=
    OddCoefficients.eval_dθ_of_eq_sum (univ : Finset (Fin L)) (U 0)
      (fun l t ↦ m 0 l * X 0 l t) (fun l ↦ scalarAngularBasis L l)
      (fun l t ↦ -polarAngularBasis L l t) hU0
      (fun l t ↦ hasDerivAt_scalarAngularBasis L l t) β θ
  have ht1 : (U 1).dθ.eval β θ =
      ∑ l : Fin L, m 1 l * X 1 l β * deriv (polarAngularBasis L l) θ :=
    OddCoefficients.eval_dθ_of_eq_sum (univ : Finset (Fin L)) (U 1)
      (fun l t ↦ m 1 l * X 1 l t) (fun l ↦ polarAngularBasis L l)
      (fun l t ↦ deriv (polarAngularBasis L l) t) hU1
      (fun l t ↦ (hasDerivAt_polarAngularBasis L l t).differentiableAt.hasDerivAt) β θ
  have ht2 : (U 2).dθ.eval β θ = ∑ l : Fin L,
      m 2 l * X 2 l β * ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) :=
    OddCoefficients.eval_dθ_of_eq_sum (univ : Finset (Fin L)) (U 2)
      (fun l t ↦ m 2 l * X 2 l t) (fun l ↦ evenSineMode l)
      (fun l t ↦ (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * t)) hU2
      (fun l t ↦ hasDerivAt_evenSineMode l t) β θ
  have h01 : (W 0 1).eval β θ = -∑ l : Fin L,
      (m 0 l * (1 / s * X 0 l β) + m 1 l * (1 / s * X 1 l β)) * polarAngularBasis L l θ := by
    rw [hW.zero_one β θ, ht0, hU1 β θ, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have h11 : (W 1 1).eval β θ = ∑ l : Fin L,
      (m 1 l * (1 / s * X 1 l β) * deriv (polarAngularBasis L l) θ +
        m 0 l * (1 / s * X 0 l β) * scalarAngularBasis L l θ) := by
    rw [hW.one_one β θ, ht1, hU0 β θ, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have h21 : (W 2 1).eval β θ = ∑ l : Fin L, m 2 l * (1 / s * X 2 l β) *
      ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) := by
    rw [hW.two_one β θ, ht2, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have h02 : (W 0 2).eval β θ =
      -∑ l : Fin L, m 2 l * (1 / s * X 2 l β) * evenSineMode l θ := by
    rw [hW.zero_two β θ, hU2 β θ, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have h12 : (W 1 2).eval β θ * Real.sin θ =
      -∑ l : Fin L, m 2 l * (1 / s * X 2 l β) * (evenSineMode l θ * Real.cos θ) := by
    rw [hW.one_two_mul_sin β θ, hU2 β θ, mul_sum, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have h22 : (W 2 2).eval β θ * Real.sin θ = ∑ l : Fin L,
      (m 0 l * (1 / s * X 0 l β) * (scalarAngularBasis L l θ * Real.sin θ) +
        m 1 l * (1 / s * X 1 l β) * (polarAngularBasis L l θ * Real.cos θ)) := by
    rw [hW.two_two_mul_sin β θ, hU0 β θ, hU1 β θ, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  exact ⟨hcol 0 (fun l ↦ scalarAngularBasis L l) hU0, hcol 1 (fun l ↦ polarAngularBasis L l) hU1,
    hcol 2 (fun l ↦ evenSineMode l) hU2, h01, h11, h21, h02, h12, h22⟩

namespace GradientColumnForms

variable {W : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ} {m R Q : Fin 3 → Fin L → ℝ} {β : ℝ}

/-- **The entry `(θ, φ)` at every `θ`.** If the nine sums hold at every `θ` and
`sin((2l+2)θ) = sin θ E_l(θ)` with continuous `E_l`, then
`W_12 = -∑ Q_2 E_l(θ) cos θ` at every `θ`, also where `sin θ = 0`: both sides are continuous
and agree where `sin θ ≠ 0`. -/
theorem one_two (hF : ∀ t : ℝ, GradientColumnForms L W m R Q β t) {E : Fin L → ℝ → ℝ}
    (hE : ∀ l, Continuous (E l))
    (hq : ∀ (l : Fin L) (t : ℝ), evenSineMode l t = Real.sin t * E l t) (θ : ℝ) :
    (W 1 2).eval β θ = -∑ l : Fin L, m 2 l * Q 2 l * (E l θ * Real.cos θ) := by
  refine eval_eq_of_mul_eq_mul_θ dense_sin_ne_zero
    (F := fun t ↦ -∑ l : Fin L, m 2 l * Q 2 l * (E l t * Real.cos t))
    (continuous_finsetSum _ fun l _ ↦
      continuous_const.mul ((hE l).mul Real.continuous_cos)).neg (fun t ↦ ?_) θ
  rw [(hF t).one_two_mul_sin, neg_mul, sum_mul]
  refine congrArg Neg.neg (sum_congr rfl fun l _ ↦ ?_)
  rw [hq l t]
  ring

/-- **The entry `(φ, φ)` at every `θ`.** If the nine sums hold at every `θ` and
`T_l(θ) = sin θ K_l(θ)` with continuous `K_l`, then
`W_22 = ∑ (Q_0 S_l(θ) + Q_1 K_l(θ) cos θ)` at every `θ`, also where `sin θ = 0`: both sides are
continuous and agree where `sin θ ≠ 0`. -/
theorem two_two (hF : ∀ t : ℝ, GradientColumnForms L W m R Q β t) {K : Fin L → ℝ → ℝ}
    (hK : ∀ l, Continuous (K l))
    (hq : ∀ (l : Fin L) (t : ℝ), polarAngularBasis L l t = Real.sin t * K l t) (θ : ℝ) :
    (W 2 2).eval β θ = ∑ l : Fin L, (m 0 l * Q 0 l * scalarAngularBasis L l θ +
      m 1 l * Q 1 l * (K l θ * Real.cos θ)) := by
  refine eval_eq_of_mul_eq_mul_θ dense_sin_ne_zero
    (F := fun t ↦ ∑ l : Fin L, (m 0 l * Q 0 l * scalarAngularBasis L l t +
      m 1 l * Q 1 l * (K l t * Real.cos t)))
    (continuous_finsetSum _ fun l _ ↦
      (continuous_const.mul (continuous_scalarAngularBasis L l)).add
        (continuous_const.mul ((hK l).mul Real.continuous_cos))) (fun t ↦ ?_) θ
  rw [(hF t).two_two_mul_sin, sum_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [hq l t]
  ring

/-- **The nine sums are additive in the tables and in the masks**: if they hold for `W₁` with
the mask `m₁` and for `W₂` with the mask `m₂`, with the same row numbers, they hold for
`W₁ + W₂` with the mask `m₁ + m₂`. Each line is a sum of two sums. -/
theorem add {W₁ W₂ : Fin 3 → Fin 3 → TrigPoly2 Nβ Nθ ℝ} {m₁ m₂ : Fin 3 → Fin L → ℝ} {θ : ℝ}
    (h₁ : GradientColumnForms L W₁ m₁ R Q β θ) (h₂ : GradientColumnForms L W₂ m₂ R Q β θ) :
    GradientColumnForms L (fun a b ↦ W₁ a b + W₂ a b) (fun c l ↦ m₁ c l + m₂ c l) R Q β θ := by
  have e00 : (W₁ 0 0 + W₂ 0 0).eval β θ =
      ∑ l : Fin L, (m₁ 0 l + m₂ 0 l) * R 0 l * scalarAngularBasis L l θ := by
    rw [eval_add, h₁.zero_zero, h₂.zero_zero, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have e10 : (W₁ 1 0 + W₂ 1 0).eval β θ =
      ∑ l : Fin L, (m₁ 1 l + m₂ 1 l) * R 1 l * polarAngularBasis L l θ := by
    rw [eval_add, h₁.one_zero, h₂.one_zero, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have e20 : (W₁ 2 0 + W₂ 2 0).eval β θ =
      ∑ l : Fin L, (m₁ 2 l + m₂ 2 l) * R 2 l * evenSineMode l θ := by
    rw [eval_add, h₁.two_zero, h₂.two_zero, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have e01 : (W₁ 0 1 + W₂ 0 1).eval β θ = -∑ l : Fin L,
      ((m₁ 0 l + m₂ 0 l) * Q 0 l + (m₁ 1 l + m₂ 1 l) * Q 1 l) * polarAngularBasis L l θ := by
    rw [eval_add, h₁.zero_one, h₂.zero_one, ← neg_add, ← sum_add_distrib]
    exact congrArg Neg.neg (sum_congr rfl fun l _ ↦ by ring)
  have e11 : (W₁ 1 1 + W₂ 1 1).eval β θ = ∑ l : Fin L,
      ((m₁ 1 l + m₂ 1 l) * Q 1 l * deriv (polarAngularBasis L l) θ +
        (m₁ 0 l + m₂ 0 l) * Q 0 l * scalarAngularBasis L l θ) := by
    rw [eval_add, h₁.one_one, h₂.one_one, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have e21 : (W₁ 2 1 + W₂ 2 1).eval β θ = ∑ l : Fin L,
      (m₁ 2 l + m₂ 2 l) * Q 2 l * ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ)) := by
    rw [eval_add, h₁.two_one, h₂.two_one, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  have e02 : (W₁ 0 2 + W₂ 0 2).eval β θ =
      -∑ l : Fin L, (m₁ 2 l + m₂ 2 l) * Q 2 l * evenSineMode l θ := by
    rw [eval_add, h₁.zero_two, h₂.zero_two, ← neg_add, ← sum_add_distrib]
    exact congrArg Neg.neg (sum_congr rfl fun l _ ↦ by ring)
  have e12 : (W₁ 1 2 + W₂ 1 2).eval β θ * Real.sin θ =
      -∑ l : Fin L, (m₁ 2 l + m₂ 2 l) * Q 2 l * (evenSineMode l θ * Real.cos θ) := by
    rw [eval_add, add_mul, h₁.one_two_mul_sin, h₂.one_two_mul_sin, ← neg_add,
      ← sum_add_distrib]
    exact congrArg Neg.neg (sum_congr rfl fun l _ ↦ by ring)
  have e22 : (W₁ 2 2 + W₂ 2 2).eval β θ * Real.sin θ = ∑ l : Fin L,
      ((m₁ 0 l + m₂ 0 l) * Q 0 l * (scalarAngularBasis L l θ * Real.sin θ) +
        (m₁ 1 l + m₂ 1 l) * Q 1 l * (polarAngularBasis L l θ * Real.cos θ)) := by
    rw [eval_add, add_mul, h₁.two_two_mul_sin, h₂.two_two_mul_sin, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring
  exact ⟨e00, e10, e20, e01, e11, e21, e02, e12, e22⟩

end GradientColumnForms

/-- Every column of a component belongs to exactly one of its two parts: the masks of the two
parts add up to `1`, for every component and every column. -/
theorem partMask_zero_add_partMask_one (c : Fin 3) (l : ℕ) :
    partMask 0 c l + partMask 1 c l = 1 := by
  by_cases hc : c = 2
  · simp [partMask, hc]
  · by_cases hl : l = 0 <;> simp [partMask, hc, hl]

namespace CandidateCoefficients

variable {M : ℕ} (B : CandidateCoefficients M L)

/-! ### The numbers of a row -/

/-- The `β`-derivative of the column sum of component `c` in the column `l` at `β`, as a sum
over the modes: the radial array and the polar overwrite against the derivatives of the radial
modes of the column, the swirl array against `(2m+2) cos((2m+2)β)`. -/
def columnSlope (c : Fin 3) (l : Fin L) (β : ℝ) : ℝ :=
  ![∑ m : Fin M, B.radial m l * radialModeDerivative l m β,
    ∑ m : Fin (M + 1), B.overwrittenPolar m l * radialModeDerivative l m β,
    ∑ m : Fin M, B.swirl m l *
      ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β))] c

/-- **The column sum has the derivative `columnSlope` at every `β`**, for every stored odd
field, every component and every column: the three sums are differentiated term by term. -/
theorem hasDerivAt_columnValue_columnSlope (c : Fin 3) (l : Fin L) (β : ℝ) :
    HasDerivAt (fun t ↦ B.columnValue c l t) (B.columnSlope c l β) β := by
  have h0 : HasDerivAt (fun t ↦ radialEvaluation M l t (fun m ↦ B.radial m l))
      (∑ m : Fin M, B.radial m l * radialModeDerivative l m β) β :=
    hasDerivAt_radialEvaluation M l (fun m ↦ B.radial m l) β
  have h1 : HasDerivAt (fun t ↦ radialEvaluation (M + 1) l t (fun m ↦ B.overwrittenPolar m l))
      (∑ m : Fin (M + 1), B.overwrittenPolar m l * radialModeDerivative l m β) β :=
    hasDerivAt_radialEvaluation (M + 1) l (fun m ↦ B.overwrittenPolar m l) β
  have h2 : HasDerivAt (fun t ↦ ∑ m : Fin M, B.swirl m l * evenSineMode m t)
      (∑ m : Fin M, B.swirl m l *
        ((2 * (m : ℝ) + 2) * Real.cos ((2 * (m : ℝ) + 2) * β))) β :=
    HasDerivAt.fun_sum fun (m : Fin M) _ ↦
      (hasDerivAt_evenSineMode m β).const_mul (B.swirl m l)
  fin_cases c
  exacts [h0, h1, h2]

/-- **At `β = π/2` the slope is `columnDeriv`**, for every component and every column. For the
radial component and the swirl the two are the same sums. For the polar component `columnDeriv`
is `0`, and the statement says that the slope of the polar column sum vanishes at `π/2`: this
is true, because the column sum has the derivative `0` there (`hasDerivAt_columnValue`, from the
divergence of the radial modes), and a derivative is unique. -/
theorem columnSlope_pi_div_two (c : Fin 3) (l : Fin L) :
    B.columnSlope c l (Real.pi / 2) = B.columnDeriv c l :=
  (B.hasDerivAt_columnValue_columnSlope c l (Real.pi / 2)).unique (B.hasDerivAt_columnValue c l)

/-- The number of the row at `β` in the entries with the radial derivative, for the component
`c` and the column `l`: `s⁻¹ sin β (cos β X' - sin β X)` with the column sum `X` and its
slope. -/
def gradRadialRow (c : Fin 3) (l : Fin L) (β : ℝ) : ℝ :=
  1 / B.scale * (Real.sin β * (Real.cos β * B.columnSlope c l β - Real.sin β * B.columnValue c l β))

/-- The number of the row at `β` in the entries with `1/r`, for the component `c` and the
column `l`: `s⁻¹ X` with the column sum `X`. There is no factor `cos β`: the weight
`sin β / cos² β` of the tables cancels it. -/
def gradQuotientRow (c : Fin 3) (l : Fin L) (β : ℝ) : ℝ :=
  1 / B.scale * B.columnValue c l β

/-- **The radial number of the row of the radial component from the two column sums**: for
every column and every `β`, `gradRadialRow 0 l β = s⁻¹ (Div_l - 2 A_l)` with the radial column
sum `A_l = columnValue 0 l β` and its compactified divergence `Div_l = -μ_l columnValue 1 l β`,
`μ_l = (2l+1)(2l+2)`. The polar column sum is the divergence overwrite
(`modal_divergence_eq_zero`), and the divergence is
`sin β cos β A' + (1 + cos² β) A`. -/
theorem gradRadialRow_zero_eq (l : Fin L) (β : ℝ) :
    B.gradRadialRow 0 l β = 1 / B.scale *
      (-(angularEigenvalue l * B.columnValue 1 l β) - 2 * B.columnValue 0 l β) := by
  have hmod := modal_divergence_eq_zero (fun m ↦ B.radial m l) l β
  have hder : deriv (fun t ↦ radialEvaluation M l t (fun m ↦ B.radial m l)) β =
      B.columnSlope 0 l β :=
    (hasDerivAt_radialEvaluation M l (fun m ↦ B.radial m l) β).deriv
  have hv1 : radialEvaluation (M + 1) l β (polarCoefficients (fun m ↦ B.radial m l) l) =
      B.columnValue 1 l β := rfl
  have hv0 : radialEvaluation M l β (fun m ↦ B.radial m l) = B.columnValue 0 l β := rfl
  rw [radialDivergence, hder, hv1, hv0] at hmod
  have hs := Real.sin_two_mul β
  have hc := Real.cos_two_mul β
  have hsq := Real.sin_sq_add_cos_sq β
  rw [gradRadialRow]
  linear_combination (1 / B.scale) * hmod - (1 / B.scale * B.columnSlope 0 l β / 2) * hs -
    (1 / B.scale * B.columnValue 0 l β / 2) * hc - (1 / B.scale * B.columnValue 0 l β) * hsq

/-! ### The eighteen tables -/

/-- **The eighteen weighted derivative tables of the two parts of a stored odd field as sums
over the columns**, at every `(β, θ)`: for the part `i` (the first column for `i = 0`, the
later columns with the swirl for `i = 1`) the nine tables `partWeightedGradientTrig (i, ·)` are
the sums of `GradientColumnForms` with the mask `partMask i` and the row numbers
`gradRadialRow`, `gradQuotientRow`. Both parts have the seven formulas, and their velocity
tables are the sums of `eval_part_velocityTrig`. -/
theorem partGradientColumnForms (i : Fin 2) (β θ : ℝ) :
    GradientColumnForms L (fun a b ↦ B.partWeightedGradientTrig (i, (a, b)))
      (fun c l ↦ partMask i c l) (fun c l ↦ B.gradRadialRow c l β)
      (fun c l ↦ B.gradQuotientRow c l β) β θ := by
  have hX : ∀ (c : Fin 3) (l : Fin L) (t : ℝ),
      HasDerivAt (B.columnValue c l) (B.columnSlope c l t) t :=
    fun c l t ↦ B.hasDerivAt_columnValue_columnSlope c l t
  rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl
  · have hT : (fun a b ↦ B.partWeightedGradientTrig (0, (a, b))) =
        B.firstColumn.weightedGradientTrig := by
      funext a b
      simp [partWeightedGradientTrig]
    have hW : WeightedGradientForms B.scale B.firstColumn.velocityTrig
        B.firstColumn.weightedGradientTrig := B.firstColumn.weightedGradientForms
    have hU : ∀ (c : Fin 3) (t τ : ℝ), (B.firstColumn.velocityTrig c).eval t τ =
        ∑ l : Fin L, partMask 0 c l * B.columnValue c l t * columnAngular L c l τ :=
      fun c t τ ↦ by
        have h := B.eval_part_velocityTrig (0, c) t τ
        rw [ite_eq_left (show ((0 : Fin 2), c).1 = 0 from rfl)] at h
        exact h
    rw [hT]
    exact gradientColumnForms_of_columns (L := L) hW (fun c l ↦ partMask 0 c l) B.columnValue
      B.columnSlope hU hX β θ
  · have hT : (fun a b ↦ B.partWeightedGradientTrig (1, (a, b))) =
        B.laterWeightedGradientTrig := by
      funext a b
      simp [partWeightedGradientTrig]
    have hW : WeightedGradientForms B.scale B.laterVelocityTrig B.laterWeightedGradientTrig :=
      B.laterVelocityTrig_supported.weightedGradientForms (Nβ := 2 * M + 3 + 3)
        (Nθ := 2 * L + 1) B.scale le_rfl le_rfl
    have hU : ∀ (c : Fin 3) (t τ : ℝ), (B.laterVelocityTrig c).eval t τ =
        ∑ l : Fin L, partMask 1 c l * B.columnValue c l t * columnAngular L c l τ :=
      fun c t τ ↦ by
        have h := B.eval_part_velocityTrig (1, c) t τ
        rw [ite_eq_right (show ¬((1 : Fin 2), c).1 = 0 from
          (by decide : ¬(1 : Fin 2) = 0))] at h
        exact h
    rw [hT]
    exact gradientColumnForms_of_columns (L := L) hW (fun c l ↦ partMask 1 c l) B.columnValue
      B.columnSlope hU hX β θ

/-- **The nine weighted derivative tables of a stored odd field as sums over all columns**, at
every `(β, θ)`: the tables `weightedGradientTrig` are the sums of `GradientColumnForms` with the
mask `1` and the row numbers `gradRadialRow`, `gradQuotientRow`. The tables are those of the
first column plus those of the later part, and the masks of the two parts add up to `1`. -/
theorem gradientColumnForms (β θ : ℝ) :
    GradientColumnForms L B.weightedGradientTrig (fun _ _ ↦ 1)
      (fun c l ↦ B.gradRadialRow c l β) (fun c l ↦ B.gradQuotientRow c l β) β θ := by
  have h := (B.partGradientColumnForms 0 β θ).add (B.partGradientColumnForms 1 β θ)
  have hW : (fun a b ↦ B.partWeightedGradientTrig (0, (a, b)) +
      B.partWeightedGradientTrig (1, (a, b))) = B.weightedGradientTrig := by
    funext a b
    simp [partWeightedGradientTrig, weightedGradientTrig_eq_add]
  have hm : (fun (c : Fin 3) (l : Fin L) ↦ partMask 0 c l + partMask 1 c l) =
      fun _ _ ↦ (1 : ℝ) := by
    funext c l
    exact partMask_zero_add_partMask_one c l
  rw [← hW, ← hm]
  exact h

end CandidateCoefficients

end NavierStokes.SpectralProfile.Eigenpair
