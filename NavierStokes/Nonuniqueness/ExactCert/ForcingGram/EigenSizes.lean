/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.EigenChecks
public import NavierStokes.Nonuniqueness.Exact.Transport.OddErrorBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The sizes of the stored rows of the November eigenfunction, checked by the kernel

## Motivation

The two bridges of the raw eigenfunction of (4.57) of arXiv:2509.25116v3 (p. 40) take the sizes
of its stored rows as hypotheses: the numerators of the later columns are at most `2¹¹²`
(`EigenRowsFit 112`), the rows of column 0 fit a first stage (`FirstRows`), and the rows have
weighted sums below given numbers. Do the stored rows have these sizes?

## The idea

Yes. Each size is a test on natural numbers that the kernel runs on the stored rows, one
declaration for each array: the guard of `113` bits on every row (`signedGuardCheck`), the
weighted sums of the absolute numerators of the three arrays of the later columns
(`rowsWeightedSum`), and the two sums of the absolute numerators of each array of column 0. The
bounds of the sums are round numbers above the values of the stored rows.

## Main results

All for the stored rows of the November eigenfunction (one example).

* `eigenRad_guard`, `eigenPol_guard`, `eigenSw_guard`, `eigenRow_guard`, `eigenRowsFit`: every
  numerator of the later columns is at most `2¹¹²`; `EigenRowsFit 112`.
* `eigenRad_weightedSum_le`, `eigenPol_weightedSum_le`, `eigenSw_weightedSum_le`,
  `eigen_coeffSumCheck`: the weighted sums of the three arrays are at most `2¹²⁴`.
* `eigenA0_guard`, `eigenB0_guard`, `eigenA0_firstRows`, `eigenB0_firstRows`: the rows of
  column 0 fit a first stage with the bound `2¹¹²`.
* `sum_abs_firstData_eigenA0_le`, `sum_abs_firstData_eigenA0_mul_le`,
  `sum_abs_firstData_eigenB0_le`, `sum_abs_firstData_eigenB0_mul_le`: the four norms of the rows
  of column 0 are at most `2⁻⁹`, `2⁻⁵`, `2⁻⁷`, `2⁻²`.

## Relations

`eigenRowsFit_of_guard`, `firstRows_of_guard`, `sum_abs_firstData_le`,
`sum_abs_firstData_mul_le` (`Exact/Transport/EigenChecks.lean`), `EigenRowsFit`, `eigenRow`
(`Exact/Transport/NovemberOddBridge.lean`), `coeffSumCheck`, `rowsWeightedSum`
(`Profile/FiniteRank/InteractionTables.lean`), `FirstRows`, `firstData`
(`ExactCert/EigenResidual/FirstScalars.lean`), the stored rows `eigenRad`, `eigenPol`, `eigenSw`,
`eigenA0`, `eigenB0` (`ExactCert/EigenResidual/`), SymLean's `natAll`, `natAll_spec`,
`signedGuardCheck`, `natSum`, `slotAbs`. The results are the hypotheses `hfit` of
`abs_eigenLaterValue_sub_cosPart_le`, `hC` of `eigenKernel_dataCoeffSum_le` and `hA`, `hB`,
`hνa₀`, `hνa₁`, `hνb₀`, `hνb₁` of `abs_firstTransportedValue_sub_le`; they are used in
`ExactCert/ForcingGram/EigenParts.lean`.

## What stays open

Nothing about the sizes. The distance of the raw eigenfunction to the stored rows is not
treated here: it is the statement `EigenRowsNear` (`EigenParts.lean`), which `eigenRowsNear`
(`EigenNear.lean`) proves.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.Exact.EigenResidual

set_option Elab.async false

/-! ### The later columns: the guard of 113 bits -/

/-- The stored radial rows of the later columns pass the guard of `113` bits. -/
theorem eigenRad_guard :
    natAll 301 (fun m ↦ signedGuardCheck 224 113 150 (eigenRad m)) = true := by
  cega

/-- The stored polar rows of the later columns pass the guard of `113` bits. -/
theorem eigenPol_guard :
    natAll 301 (fun m ↦ signedGuardCheck 224 113 150 (eigenPol m)) = true := by
  cega

/-- The stored swirl rows pass the guard of `113` bits. -/
theorem eigenSw_guard :
    natAll 301 (fun m ↦ signedGuardCheck 224 113 150 (eigenSw m)) = true := by
  cega

/-- Every stored row of the three arrays of the later columns passes the guard of `113`
bits. -/
theorem eigenRow_guard {A m : ℕ} (hA : A < 3) (hm : m < 301) :
    signedGuardCheck 224 113 150 (eigenRow A m) = true := by
  interval_cases A
  · rw [eigenRow_zero]
    exact natAll_spec eigenRad_guard hm
  · rw [eigenRow_one]
    exact natAll_spec eigenPol_guard hm
  · rw [eigenRow_two]
    exact natAll_spec eigenSw_guard hm

/-- **The stored numerators of the later columns of the November eigenfunction are at most
`2¹¹²`** in absolute value. -/
theorem eigenRowsFit : EigenRowsFit 112 :=
  eigenRowsFit_of_guard fun _ hA _ hm ↦ eigenRow_guard hA hm

/-! ### The later columns: the weighted sums -/

/-- The weighted sum of the absolute numerators of the stored radial rows is at most `2¹²⁴`. -/
theorem eigenRad_weightedSum_le : rowsWeightedSum 300 150 224 eigenRad ≤ 2 ^ 124 := by
  cega

/-- The weighted sum of the absolute numerators of the stored polar rows is at most `2¹²⁴`. -/
theorem eigenPol_weightedSum_le : rowsWeightedSum (300 + 1) 150 224 eigenPol ≤ 2 ^ 124 := by
  cega

/-- The weighted sum of the absolute numerators of the stored swirl rows is at most `2¹²⁴`. -/
theorem eigenSw_weightedSum_le : rowsWeightedSum 300 150 224 eigenSw ≤ 2 ^ 124 := by
  cega

/-- **The stored rows of the later columns pass level 8's `coeffSumCheck`** with the bound
`2¹²⁴`: the weighted `ℓ¹` norms of the three arrays on the grid `2⁻¹²⁰` are at most `16`. -/
theorem eigen_coeffSumCheck :
    coeffSumCheck 300 150 224 (2 ^ 124) eigenRad eigenPol eigenSw = true := by
  simp only [coeffSumCheck, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨eigenRad_weightedSum_le, eigenPol_weightedSum_le⟩, eigenSw_weightedSum_le⟩

/-! ### Column 0 -/

/-- The stored radial rows of column 0 pass the guard of `113` bits. -/
theorem eigenA0_guard :
    natAll 300 (fun m ↦ signedGuardCheck 224 113 1 (eigenA0 m)) = true := by
  cega

/-- The stored polar rows of column 0 pass the guard of `113` bits. -/
theorem eigenB0_guard :
    natAll (300 + 1) (fun m ↦ signedGuardCheck 224 113 1 (eigenB0 m)) = true := by
  cega

/-- A stored radial row of column 0 is one slot: it is read through a mask of 224 bits. -/
theorem eigenA0_lt (m : ℕ) : eigenA0 m < 2 ^ 224 :=
  slot_lt 224 0 _

/-- A stored polar row of column 0 is one slot: it is read through a mask of 224 bits. -/
theorem eigenB0_lt (m : ℕ) : eigenB0 m < 2 ^ 224 :=
  slot_lt 224 0 _

/-- **The stored radial rows of column 0 fit a first stage** of the odd layout with 300 radial
modes, with the bound `2¹¹²` of their numerators. -/
theorem eigenA0_firstRows : FirstRows 300 300 eigenA0 (2 ^ 112) :=
  firstRows_of_guard (by norm_num) (fun m _ ↦ eigenA0_lt m)
    fun _ hm ↦ natAll_spec eigenA0_guard hm

/-- **The stored polar rows of column 0 fit a first stage** of the odd layout with 300 radial
modes, with the bound `2¹¹²` of their numerators. -/
theorem eigenB0_firstRows : FirstRows (300 + 1) 300 eigenB0 (2 ^ 112) :=
  firstRows_of_guard (by norm_num) (fun m _ ↦ eigenB0_lt m)
    fun _ hm ↦ natAll_spec eigenB0_guard hm

/-- The absolute numerators of the stored radial rows of column 0 add up to at most `2¹¹¹`. -/
theorem eigenA0_sum_le : natSum 300 (fun m ↦ slotAbs 224 0 (eigenA0 m)) ≤ 2 ^ 111 := by
  cega

/-- The absolute numerators of the stored radial rows of column 0 with the weights `2m + 1` add
up to at most `2¹¹⁵`. -/
theorem eigenA0_weightedSum_le :
    natSum 300 (fun m ↦ (2 * m + 1) * slotAbs 224 0 (eigenA0 m)) ≤ 2 ^ 115 := by
  cega

/-- The absolute numerators of the stored polar rows of column 0 add up to at most `2¹¹³`. -/
theorem eigenB0_sum_le : natSum (300 + 1) (fun m ↦ slotAbs 224 0 (eigenB0 m)) ≤ 2 ^ 113 := by
  cega

/-- The absolute numerators of the stored polar rows of column 0 with the weights `2m + 1` add
up to at most `2¹¹⁸`. -/
theorem eigenB0_weightedSum_le :
    natSum (300 + 1) (fun m ↦ (2 * m + 1) * slotAbs 224 0 (eigenB0 m)) ≤ 2 ^ 118 := by
  cega

/-- **The norm of the stored radial rows of column 0** is at most `2⁻⁹`. -/
theorem sum_abs_firstData_eigenA0_le : ∑ m ∈ range 300, |firstData eigenA0 m| ≤ 1 / 2 ^ 9 :=
  (sum_abs_firstData_le eigenA0_sum_le).trans (le_of_eq (by norm_num))

/-- **The norm of the stored radial rows of column 0 with the weights `2m + 1`** is at most
`2⁻⁵`. -/
theorem sum_abs_firstData_eigenA0_mul_le :
    ∑ m ∈ range 300, |firstData eigenA0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / 2 ^ 5 :=
  (sum_abs_firstData_mul_le eigenA0_weightedSum_le).trans (le_of_eq (by norm_num))

/-- **The norm of the stored polar rows of column 0** is at most `2⁻⁷`. -/
theorem sum_abs_firstData_eigenB0_le :
    ∑ m ∈ range (300 + 1), |firstData eigenB0 m| ≤ 1 / 2 ^ 7 :=
  (sum_abs_firstData_le eigenB0_sum_le).trans (le_of_eq (by norm_num))

/-- **The norm of the stored polar rows of column 0 with the weights `2m + 1`** is at most
`2⁻²`. -/
theorem sum_abs_firstData_eigenB0_mul_le :
    ∑ m ∈ range (300 + 1), |firstData eigenB0 m| * ((2 * m + 1 : ℕ) : ℝ) ≤ 1 / 2 ^ 2 :=
  (sum_abs_firstData_mul_le eigenB0_weightedSum_le).trans (le_of_eq (by norm_num))

end NavierStokes.Nonuniqueness.Exact.November
