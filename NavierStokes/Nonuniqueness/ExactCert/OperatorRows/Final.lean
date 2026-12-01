/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.WeightBounds
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.InstanceData
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualOutside.FinalUniform
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorTotalCoef

/-!
# (4.77) from the bounds of the mesh rows of the operator family

## Motivation

`November.even_residual_le_of_operator_le` gives the bound (4.77) of arXiv:2509.25116v3 (p. 43) from
one hypothesis: the operator part of every residual less its stored table has norm at most
`1.5 · 10⁻⁵` over `ℝ³`. The kernel family of the operator rows has a stored value for each of
the three forms of every mesh row and field, and a total of these values. Which statement
about the mesh rows is left between the family and (4.77)?

## The idea

One statement for each field, `OpRowBound j err`: at every row of the mesh `1410` the term
`τ V + P G + 2 M C` of the exact rows is at most the combination of the three integers of the
program with the coefficients of the polarized bound for the parameter `1`, plus an error
`err i`. This is the conclusion of `polar_program_row_le` for the record of the November data.
Everything after it is proved here: the integers of the program are below their stored values
(`opKernel_stored`), the coefficients are below the integer coefficients
(`opWeights_coef_mem`), the total of the stored values with the integer coefficients is at most
`1.25 · 10⁻¹⁵` (`opTotalAt_le`, a kernel check), and
`3.15 · 4 · 22³ · (1.25 · 10⁻¹⁵ + 4 · 10⁻¹⁶) ≤ (1.5 · 10⁻⁵)²`.

## Main results

One example (the November data).

* `opFormV`, `opFormG`, `opFormC`: the three integers of the program at a row, in the units of
  the exact forms.
* `OpRowBound`: the statement about the mesh rows of a field.
* `integral_sq_operatorEven_sub_le_of_rows`: the operator part of the residual `j` less its
  stored table has energy at most `(1.5 · 10⁻⁵)²` if `OpRowBound j err` holds with errors of
  sum at most `4 · 10⁻¹⁶`.
* `even_residual_le_of_rows`: `EvenResidualLe` from these bounds for the 18 fields.

## Relations

`integral_sq_fieldOperator_sub_le_sq_of_opTotal` (`Exact/InverseResidual/OperatorTotal.lean`),
`polar_program_row_le` (`OperatorRowProgram.lean`), `div_div_le_div_of_le_two_pow_mul`
(`OperatorTotalCoef.lean`), `opKernel_stored` (`Instance.lean`),
`opWeights_coef_mem` (`WeightBounds.lean`), `opTotalAt_le` (`TotalCheck.lean`),
`even_residual_le_of_operator_le` (`../InverseResidualOutside/FinalUniform.lean`).

## What stays open

(4.77) is not proved in this module: `OpRowBound j err` is a hypothesis of
`even_residual_le_of_rows`. It follows from `polar_program_row_le` with the distances of the rows of
the program from the exact rows, their parity and their sizes (`RowBound.lean`), which are proved
for the November record in `NodeStages.lean`, `NodeVectors.lean`, `LeafRounded.lean` and
`LeafMoved.lean`. `November.even_residual_le` (`EvenResidualBound.lean`) is (4.77) with no
hypothesis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)

/-- The first integer of the program at the row `i` of the field `j`, in the units of the form
`V` of the exact rows: over `2^524` and `22⁴`. -/
def opFormV (j i : ℕ) : ℝ := ((opKernel.forms i j).1 : ℝ) / 2 ^ (2 * 222 + 80) / (22 ^ 2) ^ 2

/-- The second integer of the program at the row `i` of the field `j`, in the units of the form
`G`: over `2^524` and `22²`. -/
def opFormG (j i : ℕ) : ℝ := ((opKernel.forms i j).2.1 : ℝ) / 2 ^ (2 * 222 + 80) / 22 ^ 2

/-- The third integer of the program at the row `i` of the field `j`, in the units of the form
`C`: over `2^524` and `22³`. -/
def opFormC (j i : ℕ) : ℝ :=
  ((opKernel.forms i j).2.2 : ℝ) / 2 ^ (2 * 222 + 80) / (22 ^ 2 * 22)

/-- **The bound of the mesh rows of the field `j`** with the errors `err`: at every row of the
mesh `1410`, the term `τ V + P G + 2 M C` of the exact rows of the operator part less the stored
table is at most the combination of the three integers of the program with the coefficients of
the polarized bound for the parameter `1`, plus `err i`. -/
def OpRowBound (j : Fin 18) (err : Fin (1410 + 1) → ℝ) : Prop :=
  ∀ i : Fin (1410 + 1),
    splitTau 1410 i * velRowForm (operatorEven j) profile
          (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j)) (betaNode 1410 i) +
        splitPress 1 1410 i * pressRowForm (operatorEven j) (betaNode 1410 i) +
        2 * splitMix 1 1410 i * mixRowForm (operatorEven j) profile
          (tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j)) (betaNode 1410 i) ≤
      (splitTau 1410 i + 1 * (splitTau 1410 i ^ 2 + splitMix 1 1410 i ^ 2)) * opFormV j i +
        (splitPress 1 1410 i + 1 * (splitPress 1 1410 i ^ 2 + splitMix 1 1410 i ^ 2)) *
          opFormG j i +
        (2 * splitMix 1 1410 i + 1 * (2 * splitTau 1410 i * splitMix 1 1410 i +
          2 * splitPress 1 1410 i * splitMix 1 1410 i)) * opFormC j i + err i

/-- The denominator of the coefficient of the form `V` is positive: a kernel check. -/
theorem opWeights_dV_pos : 0 < opWeights.dV := by cega

/-- The denominator of the coefficient of the form `G` is positive: a kernel check. -/
theorem opWeights_dG_pos : 0 < opWeights.dG := by cega

/-- The denominator of the coefficient of the form `C` is positive: a kernel check. -/
theorem opWeights_dC_pos : 0 < opWeights.dC := by cega

/-- **The operator part of a November residual less its stored table from the bounds of the
mesh rows.** If the rows of the field `j` satisfy `OpRowBound j err` and the errors have sum at
most `4 · 10⁻¹⁶`, then the energy over `ℝ³` of
`fieldOperator profile (operatorEven j) - tableField 22 (inverseTable j)` is at most
`(1.5 · 10⁻⁵)²`. The stored values, the integer coefficients and their total are kernel
checks of the family; only the bound of the rows is a hypothesis. -/
theorem integral_sq_operatorEven_sub_le_of_rows (j : Fin 18) {err : Fin (1410 + 1) → ℝ}
    {Etot : ℝ} (hrow : OpRowBound j err) (herr : ∑ i, err i ≤ Etot)
    (hE : Etot ≤ 4 / 10 ^ 16) :
    ∫ y, ‖DecayingCoefficients.fieldOperator profile (operatorEven j) y -
      tableField 22 (inverseTable j) y‖ ^ 2 ≤ (15 / 10 ^ 6 : ℝ) ^ 2 := by
  have hT := opTotalAt_le j.isLt
  have hb : (3.15 : ℝ) * (4 * (operatorEven j).scale ^ 3 * (((opTotalAt j : ℤ) : ℝ) /
      (((opWeights.dV * Nat.mul (Nat.pow 2 150) (Nat.pow 22 4) : ℕ) : ℝ) *
        ((opWeights.dG * Nat.mul (Nat.pow 2 150) (Nat.pow 22 2) : ℕ) : ℝ) *
        ((opWeights.dC * Nat.mul (Nat.pow 2 150) (Nat.pow 22 3) : ℕ) : ℝ)) + Etot)) ≤
      (15 / 10 ^ 6 : ℝ) ^ 2 := by
    rw [operatorEven_scale]
    change (3.15 : ℝ) * (4 * 22 ^ 3 * ((opTotalAt j : ℝ) /
      ((opTotalD1 : ℝ) * (opTotalD2 : ℝ) * (opTotalD3 : ℝ)) + Etot)) ≤ _
    have h1 : (opTotalAt j : ℝ) / ((opTotalD1 : ℝ) * (opTotalD2 : ℝ) * (opTotalD3 : ℝ)) + Etot ≤
        125 / 10 ^ 17 + 4 / 10 ^ 16 := add_le_add hT hE
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3.15 * (4 * 22 ^ 3))
    have h3 : (3.15 : ℝ) * (4 * 22 ^ 3) * (125 / 10 ^ 17 + 4 / 10 ^ 16) ≤ (15 / 10 ^ 6) ^ 2 := by
      norm_num
    linarith
  have hEV : ((Nat.mul (Nat.pow 2 150) (Nat.pow 22 4) : ℕ) : ℝ) =
      2 ^ (2 * 222 + 80 - 374) * (22 ^ 2) ^ 2 := by
    rw [Nat.mul_eq, Nat.pow_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show 2 * 222 + 80 - 374 = 150 from rfl]
    norm_num
  have hEG : ((Nat.mul (Nat.pow 2 150) (Nat.pow 22 2) : ℕ) : ℝ) =
      2 ^ (2 * 222 + 80 - 374) * 22 ^ 2 := by
    rw [Nat.mul_eq, Nat.pow_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show 2 * 222 + 80 - 374 = 150 from rfl]
    norm_num
  have hEC : ((Nat.mul (Nat.pow 2 150) (Nat.pow 22 3) : ℕ) : ℝ) =
      2 ^ (2 * 222 + 80 - 374) * (22 ^ 2 * 22) := by
    rw [Nat.mul_eq, Nat.pow_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      show 2 * 222 + 80 - 374 = 150 from rfl]
    norm_num
  have h := integral_sq_fieldOperator_sub_le_sq_of_opTotal (operatorEven j) profile
    (pr := tableLaurentRow (tableCoeffs inverseTableLayout inverseTableRow j))
    (operatorEven_scale_pos j) (profile_scale.trans (operatorEven_scale j).symm)
    (velocityParity_inverseTable j) (tableRows_inverseTable j) (Nn := 1410) (P := 1001)
    (by norm_num) (by norm_num) (j := j) (Dv := opWeights.dV) (Dg := opWeights.dG)
    (Dc := opWeights.dC) (EV := Nat.mul (Nat.pow 2 150) (Nat.pow 22 4))
    (EG := Nat.mul (Nat.pow 2 150) (Nat.pow 22 2)) (EC := Nat.mul (Nat.pow 2 150) (Nat.pow 22 3))
    (AV := opWeights.coefV) (AG := opWeights.coefG) (ACh := opWeights.coefCH)
    (ACl := opWeights.coefCL) (S := opRowStored)
    (aV := fun i ↦ splitTau 1410 i + 1 * (splitTau 1410 i ^ 2 + splitMix 1 1410 i ^ 2))
    (aG := fun i ↦ splitPress 1 1410 i + 1 * (splitPress 1 1410 i ^ 2 + splitMix 1 1410 i ^ 2))
    (aC := fun i ↦ 2 * splitMix 1 1410 i + 1 * (2 * splitTau 1410 i * splitMix 1 1410 i +
      2 * splitPress 1 1410 i * splitMix 1 1410 i))
    (V' := fun i ↦ opFormV j i) (G' := fun i ↦ opFormG j i) (C' := fun i ↦ opFormC j i)
    (err := err) (Etot := Etot) (πh := 3.15) (x := 15 / 10 ^ 6) (bound := opTotalAt j)
    hrow opWeights_dV_pos opWeights_dG_pos opWeights_dC_pos (by decide) (by decide) (by decide)
    (fun i ↦ (opWeights_coef_mem i).1.1) (fun i ↦ (opWeights_coef_mem i).1.2)
    (fun i ↦ (opWeights_coef_mem i).2.1.1) (fun i ↦ (opWeights_coef_mem i).2.1.2)
    (fun i ↦ (opWeights_coef_mem i).2.2.1) (fun i ↦ (opWeights_coef_mem i).2.2.2.1)
    (fun i ↦ (opWeights_coef_mem i).2.2.2.2)
    (fun i ↦ div_div_le_div_of_le_two_pow_mul (by norm_num) (by norm_num) hEV
      (opKernel_stored (Nat.lt_succ_iff.mp i.isLt) j.isLt).1.1)
    (fun i ↦ div_div_le_div_of_le_two_pow_mul (by norm_num) (by norm_num) hEG
      (opKernel_stored (Nat.lt_succ_iff.mp i.isLt) j.isLt).2.1.1)
    (fun i ↦ div_div_le_div_of_le_two_pow_mul (by norm_num) (by norm_num) hEC
      (opKernel_stored (Nat.lt_succ_iff.mp i.isLt) j.isLt).2.2.1)
    herr (Real.pi_lt_d20.le.trans (by norm_num)) le_rfl hb
  rw [operatorEven_scale] at h
  exact h

/-- **(4.77) from the bounds of the mesh rows** of the 18 fields: if for every field the rows of
the mesh `1410` satisfy `OpRowBound j (err j)` with errors of sum at most `4 · 10⁻¹⁶`, then
`EvenResidualLe` holds. Conditional: the bounds of the rows are hypotheses. -/
theorem even_residual_le_of_rows {err : Fin 18 → Fin (1410 + 1) → ℝ}
    (hrow : ∀ j : Fin 18, OpRowBound j (err j))
    (herr : ∀ j : Fin 18, ∑ i, err j i ≤ 4 / 10 ^ 16) : EvenResidualLe :=
  even_residual_le_of_operator_le fun j ↦
    integral_sq_operatorEven_sub_le_of_rows j (hrow j) (herr j) le_rfl

end NavierStokes.Nonuniqueness.Exact.November
