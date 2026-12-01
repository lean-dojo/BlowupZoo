/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.PeriodSums
public import NavierStokes.Nonuniqueness.Exact.RowPairing.DifferenceRows

/-!
# The rows of the columns `R_j - μ_j v_raw` of a node, near the rows of their tables

## Motivation

For (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) the node tests of
`NodeCheck.lean` compare the forms `⟨T_j, T_j⟩` of the integer rows `columnRows` with stored
numbers. The rows are formed on integers, as the residual rows minus the integer
`μ_j · 22² · 2^142` times the moved velocity rows. Of which field are they the rows, and how
near are they to the rows of its tables?

## The idea

The field is `R_j - μ_j v_raw`, with the stored eigenfunction not normalized: its tables are
the residual tables of `Φ_j` minus `μ_j` times the padded weighted velocity tables. The integer
`multiplierNumerator j` is `μ_j · 22² · 2^142` exactly (a comparison of rational numbers for the
25 fields), so the scales `22² · 2^222` of the residual rows and `2^80` of the velocity rows
meet: `multiplierNumerator j · 2^80 = μ_j · 22² · 2^222`. A passed test gives the residual
rows within `14 / 10^13` and the velocity rows within `2^-51` of the rows of their tables, so
by `VelocityRowsNear.sub_smul_resize` the rows of the column are within
`14 / 10^13 + |μ_j| / 2^51` of the rows of the tables of the column, on the window `1001`. The
test also bounds their checked sizes by the stored cap.

The field is defined for every scalar `c` in the place of `μ_j`: the column of the paper,
`R_j - μ_j v̄` with `v̄ = v_raw / ‖v_raw‖`, is the member `c = μ_j / ‖v_raw‖`.

## Main results

One example, the November data at the mesh `2008`.

* `residualTableOddOf`, `residualTableOddOfTrig`, `isTableField_residualTableOddOf` (every
  `lam`, every scalar `c`, the 25 fields): the field `R_j(lam) - c v_raw` is known through its
  tables of the degrees `(2007, 1001)` at the scale `22`.
* `residualTableOdd_eq_residualTableOddOf` (every `lam`): the field `T_j` of
  `Candidates/OddResidualTable.lean` is the member `c = μ_j / ‖v_raw‖`.
* `multiplierNumerator_eq`, `natAbs_multiplierNumerator_le`, `cast_multiplierNumerator` (the
  25 fields): `multiplierNumerator j = μ_j · 22² · 2^142`, and its absolute value is at most
  `2^156`.
* `columnRowsNear_of_fieldsCheck` (all stored values `L` that pass): the three rows
  `columnRows j₀ n a j` are near the rows of the tables of `R_{j₀+j} - μ_{j₀+j} v_raw` at the
  stored eigenvalue, at `β = a π / 4016`, on the window `1001`, at the scale `22² · 2^222`,
  within `14 / 10^13 + |μ_{j₀+j}| / 2^51`, with sums of absolute values at most
  `storedCapT L`.

## Relations

`fieldsCheck`, `columnRows`, `multiplierNumerator`, `storedCapT` (`NodeCheck.lean`);
`OddPrograms.inverseRowKernel_trigTableLiteral2008_residualRowsNear`,
`eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear`
(`ExactCert/OddPrograms/InverseRows.lean`, `EigenVelocityRows.lean`);
`VelocityRowsNear.sub_smul_resize` (`Exact/RowPairing/DifferenceRows.lean`), `of_pairFormsCheck`,
`VelocityRowsNear.of_zAbsSum_le` (`Exact/RowPairing/NodeSound.lean`);
`November.isTableField_rawEigenfunction`, `November.isTableField_rawResidual_rawInverseOdd`,
`November.residualTableOdd` (`Exact/Candidates/OddResidualTable.lean`).
`residualRowsNear_of_fieldsCheck` and
`velocityRowsNear_of_fieldsCheck` (`PeriodSums.lean`) are the same statement for the two parts
of the column.

## What stays open

No node is tested here. The sum over the nodes with the weights of an interval of `β` that
ends at `π/2` and the step from `v_raw` to `v̄` are not in this module. The tables of
`November.residualTableOdd` are not shown to be the member `c = μ_j / ‖v_raw‖` of
`residualTableOddOfTrig` (the fields are).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems.Spherical
open CAS.Analysis CAS.Numerics NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual NavierStokes.Nonuniqueness.Exact.OddPrograms
open NavierStokes.Nonuniqueness.Exact.RowPairing NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθ₀ velocityParityθπ)
open NavierStokes.Nonuniqueness.Determinant (betaNode)

/-! ### The field `R_j - c v_raw` and its tables -/

/-- **The field `R_j(lam) - c v_raw`**: the residual `𝓛^U Φ_j - lam Φ_j - ∇p_j` of the stored
odd inverse field `j` minus `c` times the stored eigenfunction, not normalized. The node
family tests the member `c = μ_j`; the table part `T_j` of the raw residual column is the
member `c = μ_j / ‖v_raw‖` (`residualTableOdd_eq_residualTableOddOf`). -/
def residualTableOddOf (lam c : ℝ) (j : Fin 25) : ℝ^3 → ℝ^3 :=
  (rawInverseOdd j).rawResidual profile lam - c • rawEigenfunction.cartesianVelocity

/-- The tables of `R_j(lam) - c v_raw`, of the degrees `(2007, 1001)`: the residual tables of
`Φ_j` at `lam` minus `c` times the padded weighted velocity tables of the stored
eigenfunction. -/
def residualTableOddOfTrig (lam c : ℝ) (j : Fin 25) : Fin 3 → TrigPoly2 2007 1001 ℝ :=
  fun k ↦ ((rawInverseOdd j).rawResidualTrig profile lam k : TrigPoly2 2007 1001 ℝ) -
    c • ((rawEigenfunction.weightedVelocityTrig k).resize : TrigPoly2 2007 1001 ℝ)

/-- **The field `R_j(lam) - c v_raw` is known through its tables**, at the scale `22`, with the
parities of a velocity, for every `lam` and every scalar `c`. -/
theorem isTableField_residualTableOddOf (lam c : ℝ) (j : Fin 25) :
    IsTableField 22 velocityParityθ₀ velocityParityθπ (residualTableOddOf lam c j)
      (residualTableOddOfTrig lam c j) :=
  (isTableField_rawResidual_rawInverseOdd lam j).sub
    ((isTableField_rawEigenfunction.resize (by norm_num) (by norm_num)).const_smul c)

/-- **The table part `T_j = R_j(lam) - μ_j v̄` is the member `c = μ_j / ‖v_raw‖`**, for every
`lam`: `v̄ = ‖v_raw‖⁻¹ v_raw`. -/
theorem residualTableOdd_eq_residualTableOddOf (lam : ℝ) (j : Fin 25) :
    residualTableOdd lam j = residualTableOddOf lam (multiplier j * rawNorm⁻¹) j := by
  funext x
  simp only [residualTableOdd, residualTableOddOf, Pi.sub_apply, Pi.smul_apply, vbar,
    smul_smul]

/-! ### The integer of the multiplier -/

/-- **The integer `multiplierNumerator j` is `μ_j · 22² · 2^142`**, for the 25 fields, with
`μ_j` the exact dyadic value of its binary64 word: a comparison of rational numbers by the
kernel. -/
theorem multiplierNumerator_eq : ∀ j : Fin 25,
    (multiplierNumerator j : ℚ) =
      binary64DyadicValue (Data.InverseOdd.multiplier j) * (22 ^ 2 * 2 ^ 142) := by
  cega [fast]

/-- The integers `multiplierNumerator j` of the 25 fields are at most `2^156` in absolute
value (`|μ_j| ≤ 21 < 32`, which is `OddMatrix.abs_multiplier_le`, and `22² < 2^9`). -/
theorem natAbs_multiplierNumerator_le :
    ∀ j : Fin 25, (multiplierNumerator j).natAbs ≤ 2 ^ 156 := by
  cega [fast]

/-- `multiplierNumerator j = μ_j · 22² · 2^142` as real numbers, for the 25 fields. -/
theorem cast_multiplierNumerator (j : Fin 25) :
    ((multiplierNumerator j : ℤ) : ℝ) = multiplier j * (22 ^ 2 * 2 ^ 142) := by
  have h : (((multiplierNumerator j : ℤ) : ℚ) : ℝ) =
      ((binary64DyadicValue (Data.InverseOdd.multiplier j) * (22 ^ 2 * 2 ^ 142) : ℚ) : ℝ) :=
    congrArg (fun x : ℚ ↦ (x : ℝ)) (multiplierNumerator_eq j)
  -- the multiplier is the real cast of the dyadic value of its word
  rw [multiplier]
  push_cast at h
  exact h

/-! ### The rows of a column at a node -/

-- `norm_num` compares with `2 ^ 640`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The rows of a column at a node near the rows of its tables, with the stored cap.** If
the test of the fields `j₀, …, j₀ + n - 1` passes at the node `a` with the stored value `L`,
the three rows `columnRows j₀ n a j` of the field `i = j₀ + j` are near the Laurent rows on
the window `1001` of the tables of `R_i - μ_i v_raw` at the stored eigenvalue
(`residualTableOddOfTrig rawEigenvalue μ_i`; the eigenfunction is not normalized), at
`β = a π / 4016`, at the scale `22² · 2^222`, within `14 / 10^13 + |μ_i| / 2^51`, with sums of
absolute values at most `storedCapT L`. One example: the November data at the mesh `2008`;
every stored value `L` that passes. The field is an index `i : Fin 25` with `i = j₀ + j`, so
that the statement holds no proof of `j₀ + j < 25`. -/
theorem columnRowsNear_of_fieldsCheck {j₀ n a L : ℕ} (hF : j₀ + n ≤ 25)
    (h : fieldsCheck j₀ n a L = true) {j : ℕ} (hj : j < n) {i : Fin 25}
    (hij : (i : ℕ) = j₀ + j) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (storedCapT L)
      (fun k ↦ columnRows j₀ n a j k) (residualTableOddOfTrig rawEigenvalue (multiplier i) i)
      (betaNode 2008 a) (14 / 10 ^ 13 + |multiplier i| / 2 ^ 51) := by
  rw [fieldsCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hv⟩, -⟩, hp⟩ := h
  -- one proof of the bound of the index, for every statement below
  have hi : j₀ + j < 25 := (Nat.add_lt_add_left hj j₀).trans_le hF
  obtain rfl : i = ⟨j₀ + j, hi⟩ := Fin.ext hij
  -- the two parts, with the caps of the programs
  have hX : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (2 ^ 245)
      (fun k ↦ residualRows j₀ n a j k)
      (fun k ↦ ((rawInverseOdd ⟨j₀ + j, hi⟩).rawResidualTrig profile rawEigenvalue k :
        TrigPoly2 2007 1001 ℝ))
      (betaNode 2008 a) (14 / 10 ^ 13) :=
    inverseRowKernel_trigTableLiteral2008_residualRowsNear le_rfl le_rfl hF hj hr
  have hY : VelocityRowsNear 640 300 (2 ^ 80) velocitySlotParity (2 ^ 92)
      (fun k ↦ velocityRows a k) (fun k ↦ rawEigenfunction.weightedVelocityTrig k)
      (betaNode 2008 a) (1 / 2 ^ 51) :=
    eigenRowKernel_trigTableLiteral2008_weightedVelocityRowsNear hv
  -- the parities: the window moves by the odd number `701`
  have hπ : ∀ k : Fin 3, (velocitySlotParity k + 701) % 2 = residualSlotParity k := fun k ↦ by
    have h1 : residualSlotParity k + velocitySlotParity k = 1 := by fin_cases k <;> rfl
    omega
  -- the scales
  have hc : ((multiplierNumerator (Nat.add j₀ j) : ℤ) : ℝ) * 2 ^ 80 =
      multiplier ⟨j₀ + j, hi⟩ * (22 ^ 2 * 2 ^ 222) := by
    have e : ((multiplierNumerator (Nat.add j₀ j) : ℤ) : ℝ) =
        multiplier ⟨j₀ + j, hi⟩ * (22 ^ 2 * 2 ^ 142) :=
      cast_multiplierNumerator ⟨j₀ + j, hi⟩
    rw [e]
    ring
  have h1 : VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity
      (2 ^ 245 + (multiplierNumerator (Nat.add j₀ j)).natAbs * 2 ^ 92)
      (fun k ↦ subScaledRow 640 701 (multiplierNumerator (Nat.add j₀ j))
        (residualRows j₀ n a j k) (velocityRows a k))
      (fun k ↦ ((rawInverseOdd ⟨j₀ + j, hi⟩).rawResidualTrig profile rawEigenvalue k :
          TrigPoly2 2007 1001 ℝ) -
        multiplier ⟨j₀ + j, hi⟩ •
          ((rawEigenfunction.weightedVelocityTrig k).resize : TrigPoly2 2007 1001 ℝ))
      (betaNode 2008 a) (14 / 10 ^ 13 + |multiplier ⟨j₀ + j, hi⟩| * (1 / 2 ^ 51)) :=
    hX.sub_smul_resize hY (by norm_num) (by norm_num) (by norm_num) (by norm_num) hπ
      (by positivity) (by positivity) hc
  -- the checked sizes of the rows of the column
  have h2 := (of_pairFormsCheck hp hj).2.1
  have hcap : 2 ^ 245 + (multiplierNumerator (Nat.add j₀ j)).natAbs * 2 ^ 92 ≤ 2 ^ 249 := by
    have h3 : (multiplierNumerator (Nat.add j₀ j)).natAbs ≤ 2 ^ 156 :=
      natAbs_multiplierNumerator_le ⟨j₀ + j, hi⟩
    calc 2 ^ 245 + (multiplierNumerator (Nat.add j₀ j)).natAbs * 2 ^ 92
        ≤ 2 ^ 245 + 2 ^ 156 * 2 ^ 92 :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
      _ ≤ 2 ^ 249 := by norm_num
  have h4 := h1.of_zAbsSum_le (g := 249) (by norm_num) hcap (by norm_num)
    fun k ↦ h2 k k.isLt
  exact h4.mono le_rfl (le_of_eq (by rw [mul_one_div]))

end NavierStokes.Nonuniqueness.Exact.OddPairing
