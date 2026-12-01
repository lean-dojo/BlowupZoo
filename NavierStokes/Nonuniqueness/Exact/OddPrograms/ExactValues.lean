/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.FieldOnlyValues
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ExprValues

/-!
# The row expressions at the exact leaves have the values of the residual table

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5, pp. 42-43) evaluates the three row expressions of the even
family at the leaves `residualLeaves B A lam β`. Is the series in `θ` of the entries of the
expression of the component `k` the residual table `B.rawResidualTrig A lam k` at `(β, θ)`,
times `s²`, at every `β` and every `θ`?

## The idea

The value of the series of an expression is a polynomial in the values of the series of its
27 leaves (`exprValue0`, `exprValue1`, `exprValue2` of `ExprValues.lean`), once every leaf has
the symmetry of its kind. The leaves `0` and `24` (and `1`, `25`; `2`, `26`) carry the factor
`s²`, and the products of a field series and a profile series carry `s`. So the polynomial is
`s²` times a bracket in which `s` enters only through `1/s` (`exprValue0_eq_sq_mul`): the one
fact used is `s · s / s = s`, which holds for every `s`, so the scale may be any real number,
and at the scale `0` everything vanishes. The residual table is, at every point, the sum of
three node formulas
at the exact node variables: column `0`, the pressure, the later columns
(`eval_rawResidualTrig_eq_formulas`). The values of the leaves are these node variables:
`LeafValues.lean` and `FieldOnlyValues.lean` write each series of the field as column `0` in
closed form plus tables of the later columns, and level 8 has the series of the profile. With
them the bracket and the sum of the three formulas are one polynomial identity in about sixty
numbers, which `ring` checks. No number is divided by `sin β`, `cos β` or `sin θ`.

## Main results

* `exprValue0_eq_sq_mul`, `exprValue1_eq_sq_mul`, `exprValue2_eq_sq_mul` (all values `u` of the
  leaves, all `s`, all `β`): the factor `s²` of the three polynomials.
* `laurentCos_twoCosRow` (all `θ`): the series of the leaf `23` is `2 cos θ`.
* `leafShapes_residualLeaves` (all stored odd fields `B`, profiles `A`, numbers `lam`, `β`):
  the 27 exact leaves have the symmetry of their kinds.
* `eval_rawResidualTrig_eq_formulas` (all `B`, `A`, `lam`, all `(β, θ)`, all components, all
  degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`): the residual table is the sum of the three
  node formulas at the exact node variables.
* `exprValue0_residualLeaves`, `exprValue1_residualLeaves`, `exprValue2_residualLeaves`,
  `exprValue_residualLeaves` (all `B` of any scale, all `A`, `lam`, `β`, `θ`, the same
  degrees): the polynomial of the component at the values of the exact leaves is
  `B.scale ^ 2` times the value of the residual table.
* `laurentEval_coeff_velExprOf_residualLeaves` (the same scope, all components `k`): the series
  of the entries of `velExprOf K k` at the exact leaves and scalars is `B.scale ^ 2` times
  `(B.rawResidualTrig A lam k).eval β θ`.

## Relations

`exprValue0`, `exprValue1`, `exprValue2`, `exprValue`, `leafValue`, `LeafShapes`,
`laurentEval_coeff_velExprOf` (`ExprValues.lean`); `residualLeaves` (`ExactLeaves.lean`);
`InverseResidual.velExprOf` (`Exact/InverseResidual/OperatorVelFamily.lean`). The node formulas
are `EigenResidual.firstFormula0` to `laterFormula2`
(`ExactCert/EigenResidual/NodeFormula.lean`) with `EigenResidual.eval_firstResidualTrig`,
`eval_neg_pressureGradientTrig`, `eval_laterResidualTrig`
(`ExactCert/EigenResidual/ExactVars.lean`) and `FiniteRank.OddCoefficients.eval_residualTrig_eq`
(`Exact/Odd/ResidualTable.lean`). The series of the profile are level 8's
`Determinant.laurentCos_profU_zero` to `laurentCos_profQ` with their shapes
(`Determinant/ResidualLaurent.lean`). The even family has the same statement for its own
leaves, slot by slot and without the detour through values:
`InverseResidual.coeff_velExpr0`, `coeff_velExpr1`, `coeff_velExpr2`
(`Exact/InverseResidual/OperatorRowsNear.lean`). `ExactRows.lean` of this folder turns the
value identity into the identity of the rows of entries with the Laurent rows of the table.

## What stays open

The identity of rows is not stated here. That the integer leaves of the row program are near
`residualLeaves` is the soundness of the program, in the other modules of this folder.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics
open NavierStokes.SpectralProfile.CompactifiedTrig (swirlDivSinθ radialDθDivSinβθ polarDivSinβθ
  swirlDivSinβθ)
open NavierStokes.Nonuniqueness.FiniteRank (cosMode cosModeDeriv)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 coefU coefD1 coefD2 profU profW
  profDθ profQ)
open NavierStokes.Nonuniqueness.EvenResidual (coefNq)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (firstColumnSum originQuotientMode
  eigenExactVars firstFormula pressureFormula laterFormula firstFormula0 firstFormula1
  firstFormula2 pressureFormula0 pressureFormula1 laterFormula0 laterFormula1 laterFormula2)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen opScalars velExprOf twoCosRow)
open CAS.Analysis (oddCosineQuotient)

/-! ### The factor `s²` of the three polynomials -/

/-- **The radial polynomial with the factor `s²`.** If the values of the leaves `0` and `24`
are `s² F` and `s² T`, then the value `exprValue0 u s β` is `s²` times
`F + (1/s) (sin β cos β (u₆ u₁₃ + u₃ u₁₆) + cos β (u₉ u₁₄ - 2 u₄ u₁₄ - 2 u₅ u₁₅ + u₄ u₁₉)) - T`.
For all values `u` of the leaves, all `β` and every `s`: at `s = 0` both sides are zero. The
only fact about `s` is `s · s / s = s` (`mul_self_div_self`), which holds for every `s`. -/
theorem exprValue0_eq_sq_mul (β : ℝ) {s : ℝ} {u : ℕ → ℝ} {F T : ℝ}
    (h0 : u 0 = s ^ 2 * F) (h24 : u 24 = s ^ 2 * T) :
    exprValue0 u s β =
      s ^ 2 * (F + 1 / s * (Real.sin β * Real.cos β * (u 6 * u 13 + u 3 * u 16) +
        Real.cos β * (u 9 * u 14 - 2 * (u 4 * u 14) - 2 * (u 5 * u 15) + u 4 * u 19)) - T) := by
  rw [exprValue0, h0, h24]
  linear_combination (-(Real.sin β * Real.cos β * (u 6 * u 13 + u 3 * u 16) +
    Real.cos β * (u 9 * u 14 - 2 * (u 4 * u 14) - 2 * (u 5 * u 15) + u 4 * u 19))) *
    mul_self_div_self s

/-- **The polar polynomial with the factor `s²`.** If the values of the leaves `1` and `25`
are `s² F` and `s² T`, then the value `exprValue1 u s β` is `s²` times `F` plus `1/s` times
the transport terms minus `T`. For all values `u` of the leaves, all `β` and every `s`. -/
theorem exprValue1_eq_sq_mul (β : ℝ) {s : ℝ} {u : ℕ → ℝ} {F T : ℝ}
    (h1 : u 1 = s ^ 2 * F) (h25 : u 25 = s ^ 2 * T) :
    exprValue1 u s β =
      s ^ 2 * (F + 1 / s * (Real.sin β * Real.cos β * (u 7 * u 13 + u 3 * u 17) +
        Real.cos β * (u 10 * u 14 + u 3 * u 14 + u 4 * u 20 + u 4 * u 13) -
        Real.cos β / 2 * (u 12 * (u 15 * u 23) + u 5 * (u 22 * u 23))) - T) := by
  rw [exprValue1, h1, h25]
  linear_combination (-(Real.sin β * Real.cos β * (u 7 * u 13 + u 3 * u 17) +
    Real.cos β * (u 10 * u 14 + u 3 * u 14 + u 4 * u 20 + u 4 * u 13) -
    Real.cos β / 2 * (u 12 * (u 15 * u 23) + u 5 * (u 22 * u 23)))) * mul_self_div_self s

/-- **The azimuthal polynomial with the factor `s²`.** If the values of the leaves `2` and
`26` are `s² F` and `s² T`, then the value `exprValue2 u s β` is `s²` times `F` plus `1/s`
times the transport terms minus `T`. For all values `u` of the leaves, all `β` and every
`s`. -/
theorem exprValue2_eq_sq_mul (β : ℝ) {s : ℝ} {u : ℕ → ℝ} {F T : ℝ}
    (h2 : u 2 = s ^ 2 * F) (h26 : u 26 = s ^ 2 * T) :
    exprValue2 u s β =
      s ^ 2 * (F + 1 / s * (Real.sin β * Real.cos β * (u 8 * u 13 + u 3 * u 18) +
        Real.cos β * (u 11 * u 14 + u 3 * u 15 + u 4 * u 21 + u 5 * u 13) +
        Real.cos β / 2 * (u 4 * (u 22 * u 23) + u 12 * (u 14 * u 23))) - T) := by
  rw [exprValue2, h2, h26]
  linear_combination (-(Real.sin β * Real.cos β * (u 8 * u 13 + u 3 * u 18) +
    Real.cos β * (u 11 * u 14 + u 3 * u 15 + u 4 * u 21 + u 5 * u 13) +
    Real.cos β / 2 * (u 4 * (u 22 * u 23) + u 12 * (u 14 * u 23)))) * mul_self_div_self s

/-- The series of the row `(1, 0, 1)` on the window `1` is `2 cos θ`, at every `θ`. -/
theorem laurentCos_twoCosRow (θ : ℝ) : laurentCos 1 twoCosRow θ = 2 * Real.cos θ := by
  rw [InverseResidual.twoCosRow_eq, Determinant.laurentCos_smul', Determinant.laurentCos_cosRow]

variable {M L N K Nβ Nθ : ℕ} (B : SpectralProfile.Eigenpair.CandidateCoefficients M L)
  (A : SpectralProfile.CandidateCoefficients N K)

/-! ### The shapes of the exact leaves -/

/-- **The exact leaves have the symmetry of their kinds.** For every stored odd field `B`,
every profile `A`, every number `lam` and every `β`: each of the 27 leaves of
`residualLeaves B A lam β` is a symmetric row (a cosine series) or an antisymmetric row (a sine
series) on its window, as `LeafShapes` asks. The rows of the field are combinations of the
angular rows of level 8, the rows of the profile are level 8's, and a multiple or a sum of rows
of one kind has that kind. -/
theorem leafShapes_residualLeaves (lam β : ℝ) :
    LeafShapes L K (residualLeaves B A lam β) where
  leaf0 := (isLaurentSymm_fieldOnlyRow_zero B β).smul (B.scale ^ 2)
  leaf1 := (isLaurentAnti_fieldOnlyRow_one B β).smul (B.scale ^ 2)
  leaf2 := (isLaurentAnti_fieldOnlyRow_two B β).smul (B.scale ^ 2)
  leaf3 := isLaurentSymm_fieldValueRow_zero B β
  leaf4 := isLaurentAnti_fieldValueRow_one B β
  leaf5 := isLaurentAnti_fieldValueRow_two B β
  leaf6 := isLaurentSymm_fieldWeightedRow_zero B β
  leaf7 := isLaurentAnti_fieldWeightedRow_one B β
  leaf8 := isLaurentAnti_fieldWeightedRow_two B β
  leaf9 := isLaurentAnti_fieldDθRow_zero B β
  leaf10 := isLaurentSymm_fieldDθRow_one B β
  leaf11 := isLaurentSymm_fieldDθRow_two B β
  leaf12 := isLaurentSymm_fieldQuotRow B β
  leaf13 := Determinant.isLaurentSymm_profU_zero A β
  leaf14 := Determinant.isLaurentAnti_profU_one A β
  leaf15 := Determinant.isLaurentAnti_profU_two A β
  leaf16 := Determinant.isLaurentSymm_profW_zero A β
  leaf17 := Determinant.isLaurentAnti_profW_one A β
  leaf18 := Determinant.isLaurentAnti_profW_two A β
  leaf19 := Determinant.isLaurentAnti_profDθ_zero A β
  leaf20 := Determinant.isLaurentSymm_profDθ_one A β
  leaf21 := Determinant.isLaurentSymm_profDθ_two A β
  leaf22 := Determinant.isLaurentSymm_profQ A β
  leaf23 := isLaurentSymm_twoCosRow
  leaf24 := (((isLaurentSymm_massRow_zero B β).smul lam).add
    (isLaurentSymm_pressureGradientRow_zero B β)).smul (B.scale ^ 2)
  leaf25 := (((isLaurentAnti_massRow_one B β).smul lam).add
    (isLaurentAnti_pressureGradientRow_one B β)).smul (B.scale ^ 2)
  leaf26 := (((isLaurentAnti_massRow_two B β).smul lam).add
    (isLaurentAnti_pressureGradientRow_two B β)).smul (B.scale ^ 2)

/-! ### The residual table as the sum of the three node formulas -/

/-- **The residual table is the sum of the three node formulas at the exact node variables.**
For every stored odd field `B` of scale `s`, every profile `A`, every number `lam`, every
`(β, θ)`, every component `c` and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`: the
value of `B.rawResidualTrig A lam c` is `firstFormula + pressureFormula + laterFormula` at
`κ₁ = 1/s`, `κ₂ = 1/s²` and the variables `eigenExactVars B A β θ`. The scale is any real
number. The table is the table of column `0` at the pressure multiplier `-1` plus the table of
the later columns, and the first splits by `eval_residualTrig_eq`. -/
theorem eval_rawResidualTrig_eq_formulas (lam : ℝ) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) (c : Fin 3) :
    (B.rawResidualTrig A lam c : TrigPoly2 Nβ Nθ ℝ).eval β θ =
      firstFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c +
        pressureFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c +
        laterFormula (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) c := by
  have hp := EigenResidual.eval_neg_pressureGradientTrig B A lam h₁ h₂ β θ c
  rw [SpectralProfile.Eigenpair.CandidateCoefficients.rawResidualTrig, eval_add,
    FiniteRank.OddCoefficients.eval_residualTrig_eq,
    EigenResidual.eval_firstResidualTrig B A lam h₁ h₂ β θ c,
    EigenResidual.eval_laterResidualTrig B A lam h₁ h₂ β θ c]
  linear_combination hp

/-! ### The three polynomials at the values of the exact leaves -/


/-- **The radial polynomial at the exact leaves.** For every stored odd field `B`, every
profile `A`, every `lam`, every `(β, θ)` and all degrees `Nβ ≥ 2N + 2M + 7`,
`Nθ ≥ 2K + 2L + 1`: `exprValue0` at the values of the series of the leaves
`residualLeaves B A lam β` is `B.scale ^ 2` times the radial component of the residual table
at `(β, θ)`. The scale is any real number: at the scale `0` both sides are zero. -/
theorem exprValue0_residualLeaves (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    exprValue0 (leafValue L K (residualLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.rawResidualTrig A lam 0 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have h0 : leafValue L K (residualLeaves B A lam β) θ 0 =
      B.scale ^ 2 * laurentCos (2 * L) (fieldOnlyRow B 0 β) θ := by
    change laurentCos (2 * L) (B.scale ^ 2 • fieldOnlyRow B 0 β) θ = _
    rw [Determinant.laurentCos_smul']
  have h24 : leafValue L K (residualLeaves B A lam β) θ 24 =
      B.scale ^ 2 * (lam * laurentCos (2 * L) (massRow B 0 β) θ +
        laurentCos (2 * L) (pressureGradientRow B 0 β) θ) := by
    change laurentCos (2 * L)
      (B.scale ^ 2 • (lam • massRow B 0 β + pressureGradientRow B 0 β)) θ = _
    rw [Determinant.laurentCos_smul', laurentCos_add, Determinant.laurentCos_smul']
  rw [exprValue0_eq_sq_mul β h0 h24, eval_rawResidualTrig_eq_formulas B A lam h₁ h₂ β θ 0]
  refine congrArg (B.scale ^ 2 * ·) ?_
  change laurentCos (2 * L) (fieldOnlyRow B 0 β) θ +
      1 / B.scale * (Real.sin β * Real.cos β *
          (laurentCos (2 * L) (fieldWeightedRow B 0 β) θ * laurentCos (2 * K) (profU A 0 β) θ +
            laurentCos (2 * L) (fieldValueRow B 0 β) θ *
              laurentCos (2 * K) (profW A 0 β) θ) +
        Real.cos β *
          (laurentSin (2 * L) (fieldDθRow B 0 β) θ * laurentSin (2 * K) (profU A 1 β) θ -
            2 * (laurentSin (2 * L) (fieldValueRow B 1 β) θ *
              laurentSin (2 * K) (profU A 1 β) θ) -
            2 * (laurentSin (2 * L) (fieldValueRow B 2 β) θ *
              laurentSin (2 * K) (profU A 2 β) θ) +
            laurentSin (2 * L) (fieldValueRow B 1 β) θ *
              laurentSin (2 * K) (profDθ A 0 β) θ)) -
      (lam * laurentCos (2 * L) (massRow B 0 β) θ +
        laurentCos (2 * L) (pressureGradientRow B 0 β) θ) =
    firstFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) +
      pressureFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) +
      laterFormula0 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ)
  rw [laurentCos_fieldOnlyRow_zero, laurentCos_fieldWeightedRow_zero,
    laurentCos_fieldValueRow_zero, laurentSin_fieldDθRow_zero, laurentSin_fieldValueRow_one,
    laurentSin_fieldValueRow_two, laurentCos_massRow_zero, laurentCos_pressureGradientRow_zero,
    Determinant.laurentCos_profU_zero, Determinant.laurentSin_profU_one,
    Determinant.laurentSin_profU_two, Determinant.laurentCos_profW_zero,
    Determinant.laurentSin_profDθ_zero]
  unfold firstFormula0 pressureFormula0 laterFormula0 eigenExactVars coefU coefD1 coefD2 coefNq
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The polar polynomial at the exact leaves**: `exprValue1` at the values of the series of
the leaves `residualLeaves B A lam β` is `B.scale ^ 2` times the polar component of the
residual table at `(β, θ)`, under the hypotheses of `exprValue0_residualLeaves`. The leaf `23`
has the value `2 cos θ`, which the factor `cos β / 2` of the two swirl terms halves. -/
theorem exprValue1_residualLeaves (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    exprValue1 (leafValue L K (residualLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.rawResidualTrig A lam 1 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have h1 : leafValue L K (residualLeaves B A lam β) θ 1 =
      B.scale ^ 2 * laurentSin (2 * L) (fieldOnlyRow B 1 β) θ := by
    change laurentSin (2 * L) (B.scale ^ 2 • fieldOnlyRow B 1 β) θ = _
    rw [Determinant.laurentSin_smul']
  have h25 : leafValue L K (residualLeaves B A lam β) θ 25 =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 1 β) θ +
        laurentSin (2 * L) (pressureGradientRow B 1 β) θ) := by
    change laurentSin (2 * L)
      (B.scale ^ 2 • (lam • massRow B 1 β + pressureGradientRow B 1 β)) θ = _
    rw [Determinant.laurentSin_smul', laurentSin_add, Determinant.laurentSin_smul']
  rw [exprValue1_eq_sq_mul β h1 h25, eval_rawResidualTrig_eq_formulas B A lam h₁ h₂ β θ 1]
  refine congrArg (B.scale ^ 2 * ·) ?_
  change laurentSin (2 * L) (fieldOnlyRow B 1 β) θ +
      1 / B.scale * (Real.sin β * Real.cos β *
          (laurentSin (2 * L) (fieldWeightedRow B 1 β) θ * laurentCos (2 * K) (profU A 0 β) θ +
            laurentCos (2 * L) (fieldValueRow B 0 β) θ *
              laurentSin (2 * K) (profW A 1 β) θ) +
        Real.cos β *
          (laurentCos (2 * L) (fieldDθRow B 1 β) θ * laurentSin (2 * K) (profU A 1 β) θ +
            laurentCos (2 * L) (fieldValueRow B 0 β) θ * laurentSin (2 * K) (profU A 1 β) θ +
            laurentSin (2 * L) (fieldValueRow B 1 β) θ * laurentCos (2 * K) (profDθ A 1 β) θ +
            laurentSin (2 * L) (fieldValueRow B 1 β) θ * laurentCos (2 * K) (profU A 0 β) θ) -
        Real.cos β / 2 *
          (laurentCos (2 * L) (fieldQuotRow B β) θ *
              (laurentSin (2 * K) (profU A 2 β) θ * laurentCos 1 twoCosRow θ) +
            laurentSin (2 * L) (fieldValueRow B 2 β) θ *
              (laurentCos (2 * K) (profQ A β) θ * laurentCos 1 twoCosRow θ))) -
      (lam * laurentSin (2 * L) (massRow B 1 β) θ +
        laurentSin (2 * L) (pressureGradientRow B 1 β) θ) =
    firstFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) +
      pressureFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) +
      laterFormula1 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ)
  rw [laurentSin_fieldOnlyRow_one, laurentSin_fieldWeightedRow_one,
    laurentCos_fieldValueRow_zero, laurentCos_fieldDθRow_one, laurentSin_fieldValueRow_one,
    laurentCos_fieldQuotRow, laurentSin_fieldValueRow_two, laurentSin_massRow_one,
    laurentSin_pressureGradientRow_one, laurentCos_twoCosRow,
    Determinant.laurentCos_profU_zero, Determinant.laurentSin_profU_one,
    Determinant.laurentSin_profU_two, Determinant.laurentSin_profW_one,
    Determinant.laurentCos_profDθ_one, Determinant.laurentCos_profQ]
  unfold firstFormula1 pressureFormula1 laterFormula1 eigenExactVars coefU coefD1 coefD2 coefNq
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The azimuthal polynomial at the exact leaves**: `exprValue2` at the values of the series
of the leaves `residualLeaves B A lam β` is `B.scale ^ 2` times the azimuthal component of the
residual table at `(β, θ)`, under the hypotheses of `exprValue0_residualLeaves`. The pressure
has no azimuthal part. -/
theorem exprValue2_residualLeaves (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (β θ : ℝ) :
    exprValue2 (leafValue L K (residualLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.rawResidualTrig A lam 2 : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  have h2 : leafValue L K (residualLeaves B A lam β) θ 2 =
      B.scale ^ 2 * laurentSin (2 * L) (fieldOnlyRow B 2 β) θ := by
    change laurentSin (2 * L) (B.scale ^ 2 • fieldOnlyRow B 2 β) θ = _
    rw [Determinant.laurentSin_smul']
  have h26 : leafValue L K (residualLeaves B A lam β) θ 26 =
      B.scale ^ 2 * (lam * laurentSin (2 * L) (massRow B 2 β) θ +
        laurentSin (2 * L) (pressureGradientRow B 2 β) θ) := by
    change laurentSin (2 * L)
      (B.scale ^ 2 • (lam • massRow B 2 β + pressureGradientRow B 2 β)) θ = _
    rw [Determinant.laurentSin_smul', laurentSin_add, Determinant.laurentSin_smul']
  rw [exprValue2_eq_sq_mul β h2 h26, eval_rawResidualTrig_eq_formulas B A lam h₁ h₂ β θ 2]
  refine congrArg (B.scale ^ 2 * ·) ?_
  change laurentSin (2 * L) (fieldOnlyRow B 2 β) θ +
      1 / B.scale * (Real.sin β * Real.cos β *
          (laurentSin (2 * L) (fieldWeightedRow B 2 β) θ * laurentCos (2 * K) (profU A 0 β) θ +
            laurentCos (2 * L) (fieldValueRow B 0 β) θ *
              laurentSin (2 * K) (profW A 2 β) θ) +
        Real.cos β *
          (laurentCos (2 * L) (fieldDθRow B 2 β) θ * laurentSin (2 * K) (profU A 1 β) θ +
            laurentCos (2 * L) (fieldValueRow B 0 β) θ * laurentSin (2 * K) (profU A 2 β) θ +
            laurentSin (2 * L) (fieldValueRow B 1 β) θ * laurentCos (2 * K) (profDθ A 2 β) θ +
            laurentSin (2 * L) (fieldValueRow B 2 β) θ * laurentCos (2 * K) (profU A 0 β) θ) +
        Real.cos β / 2 *
          (laurentSin (2 * L) (fieldValueRow B 1 β) θ *
              (laurentCos (2 * K) (profQ A β) θ * laurentCos 1 twoCosRow θ) +
            laurentCos (2 * L) (fieldQuotRow B β) θ *
              (laurentSin (2 * K) (profU A 1 β) θ * laurentCos 1 twoCosRow θ))) -
      (lam * laurentSin (2 * L) (massRow B 2 β) θ +
        laurentSin (2 * L) (pressureGradientRow B 2 β) θ) =
    firstFormula2 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ) + 0 +
      laterFormula2 (1 / B.scale) (1 / B.scale ^ 2) lam (eigenExactVars B A β θ)
  rw [laurentSin_fieldOnlyRow_two, laurentSin_fieldWeightedRow_two,
    laurentCos_fieldValueRow_zero, laurentCos_fieldDθRow_two, laurentSin_fieldValueRow_one,
    laurentSin_fieldValueRow_two, laurentCos_fieldQuotRow, laurentSin_massRow_two,
    laurentSin_pressureGradientRow_two, laurentCos_twoCosRow,
    Determinant.laurentCos_profU_zero, Determinant.laurentSin_profU_one,
    Determinant.laurentSin_profU_two, Determinant.laurentSin_profW_two,
    Determinant.laurentCos_profDθ_two, Determinant.laurentCos_profQ]
  unfold firstFormula2 laterFormula2 eigenExactVars coefU coefD1 coefD2 coefNq
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The polynomial of the component `k` at the exact leaves**: `exprValue k` at the values
of the series of the leaves `residualLeaves B A lam β` is `B.scale ^ 2` times the component
`k` of the residual table at `(β, θ)`. For every stored odd field `B` of any scale, every
profile `A`, every `lam`, every component, every `(β, θ)` and all degrees
`Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1`. -/
theorem exprValue_residualLeaves (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3)
    (β θ : ℝ) :
    exprValue k (leafValue L K (residualLeaves B A lam β) θ) B.scale β =
      B.scale ^ 2 * (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ := by
  fin_cases k
  · exact exprValue0_residualLeaves B A lam h₁ h₂ β θ
  · exact exprValue1_residualLeaves B A lam h₁ h₂ β θ
  · exact exprValue2_residualLeaves B A lam h₁ h₂ β θ

/-! ### The value identity -/

/-- **The row expressions at the exact leaves have the values of the residual table.** For
every stored odd field `B`, every profile `A`, every number `lam`, every component `k`, every
`β` and every `θ`, and all degrees `Nβ ≥ 2N + 2M + 7`, `Nθ ≥ 2K + 2L + 1` of the table: the
series in `θ` on the window `2L + 2K + 1` of the entries of the row expression `velExprOf K k`
at the leaves `residualLeaves B A lam β` and the scalars `opScalars B.scale β`, a cosine series
for the radial component and a sine series for the other two, has at `θ` the value
`B.scale ^ 2` times the value at `(β, θ)` of the table `B.rawResidualTrig A lam k` of the
weighted residual `L_A v - lam v - ∇q` (arXiv:2509.25116v3, Section 4.5). Nothing is assumed
about `sin β`, `cos β` or `sin θ`: the leaves are defined through quotient modes that are
trigonometric polynomials. Nothing is assumed about the scale: at the scale `0` both sides are
zero. The degrees are those that hold the table. -/
theorem laurentEval_coeff_velExprOf_residualLeaves (lam : ℝ)
    (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ) (h₂ : 2 * K + 2 * L + 1 ≤ Nθ) (k : Fin 3)
    (β θ : ℝ) :
    laurentEval (decide (k = 0)) (2 * L + 2 * K + 1)
        (RowExpr.coeff (opLeafLen L K) (residualLeaves B A lam β) (opScalars B.scale β)
          (velExprOf K k)) θ =
      B.scale ^ 2 * (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ :=
  (laurentEval_coeff_velExprOf (leafShapes_residualLeaves B A lam β) B.scale β θ k).trans
    (exprValue_residualLeaves B A lam h₁ h₂ k β θ)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
