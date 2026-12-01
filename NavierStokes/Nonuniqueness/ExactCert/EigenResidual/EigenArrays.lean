/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.LaterPolarData
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.FirstPolarData
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadChecks
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwChecks
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPrChecks
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Checks
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolChecks
public import NavierStokes.Nonuniqueness.Exact.Candidates.Eigenpair
import FloatLib.Tactic.Interval

/-!
# The stored November eigenpair as rational arrays close to the data rows

## Motivation

The soundness chain of the certificate of (4.66) of arXiv:2509.25116v3 compares the row
program with the exact residual of the stored eigenfunction `November.rawEigenfunction`. It
asks for rational arrays equal to the later radial, later polar, swirl and pressure arrays of
that field, for packed data rows, for the distance of each array from its rows, and for the
distance of column 0 from the rows of one slot. Which arrays are these, and how far are they
from the six families of stored rows?

## The idea

The stored field is filled with the exact values of the binary64 words of `up_eig.mat`, which
are rationals. The kernel has checked that every stored radial, swirl and pressure slot is the
numerator of its word on the grid `2^-120`, rounded toward zero, so each of these arrays is
within `2^-120` of its rows, and that every slot is at most `2^125`, so the rows are packed
data. The later polar array is not data: it is the stencil of the radial array, a rational
array too, and the stored polar rows are the rounded stencils of the radial rows. So it is
within `605/24 · 2^-120 + 2^-121 ≤ 26 · 2^-120` of the polar rows
(`EigenResidual.LaterPolarData`). Column 0 is treated in the same way with the rows of one
slot: `2^-120` for the radial numbers and `(2m + 4) / 4 · 2^-120 + 2^-121 ≤ 152 · 2^-120` for
the polar numbers (`EigenResidual.FirstPolarData`).

## Main results

All for one example, the stored eigenpair of the November data with 300 radial and 150 angular
modes.

* `packedData_eigenRad`, `packedData_eigenPol`, `packedData_eigenSw`, `packedData_eigenPr`:
  the four families of rows of 150 slots are packed data of the program.
* `abs_u1_sub_eigenRad_le`, `dataArray_eigenRad_of_eq_zero`, `abs_u3_sub_eigenSw_le`,
  `abs_p_sub_eigenPr_le`, `abs_u1_zero_sub_eigenA0_le`: the exact values of the stored words
  are within `2^-120` of the rows, and column 0 of the later radial rows is zero.
* `eigenU1`, `eigenRadArray`, `eigenPolArray`, `eigenSwArray`, `eigenPrArray`: the rational
  arrays. `rawEigenfunction_radial`, `rawEigenfunction_laterRadial`,
  `rawEigenfunction_laterPolar`, `rawEigenfunction_swirl`, `rawEigenfunction_pressure`: the
  arrays of the stored field are their real values.
* `abs_eigenRadArray_sub_le`, `abs_eigenPolArray_sub_le`, `abs_eigenSwArray_sub_le`,
  `abs_eigenPrArray_sub_le`: every entry of the difference of an array and the array of its
  rows is at most `2^-120`, `26 · 2^-120`, `2^-120` and `2^-120` in absolute value.
* `abs_rawEigenfunction_radial_zero_sub_firstData_le`,
  `abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le`: column 0 of the radial array
  is within `2^-120` of the rows `eigenA0`, and the overwritten polar column 0 is within
  `152 · 2^-120` of the rows `eigenB0`.

## Relations

The kernel checks are `eigenRad_check`, `eigenSw_check`, `eigenPr_check`, `eigenA0_check` and
`eigenPol_guard` (`EigenResidual.EigenRadChecks` and its four companions), with the tests of
`EigenResidual.EigenDataChecks` and `Residual.DataRows`. The equalities have the form of the
hypothesis `h` of `OddTables.Sound.abs_eigenExactVars_sub_eigenProgramVars_0` to `_28`
(`EigenResidual.FactorChain`), the packed data are their hypotheses `hrad`, `hpol`, `hsw`,
`hpr`, and the four bounds of the entries bound the tables of the differences in their
hypothesis `hΔ`. The pressure array is the field `pressure` of the stored layout: the three
pressure factors read it through `firstColumn` (`Exact/Odd/ColumnSplit.lean`), whose pressure
is `Data.Field.oddPressure` for this field (`Candidates/RawScaling.lean`). The last two
theorems are the hypotheses `hdata` of `abs_eigenExactVars_firstRadial_sub_le` and
`abs_eigenExactVars_firstPolar_sub_le` (`EigenResidual.FirstScalars`). The twin for the profile
of (4.65) is `Residual.ProfileRows` with the rational arrays of `Residual.Energy`.

## What stays open

The `ℓ¹` norms of the tables of the differences, which the hypotheses `hΔ` ask for, are not
bounded here: they follow from the bounds of the entries with the weights of each table
(`eigenTableNorm_le_eigenνΔ` of `EigenResidual.EigenNorms`, used in `eigenTableNorm_sub_le` of
`EigenResidual.NodeVars`). The stored polar words `u2` of the file play no part, as in the
authors' computation.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The stored rows are packed data -/

/-- The 300 stored radial rows of the columns `l ≥ 1` are packed data of the program. -/
theorem packedData_eigenRad : PackedData 150 300 eigenRad :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_laterDataCheck (eigenRad_check ⟨m, hm⟩)

/-- The 301 stored polar rows of the columns `l ≥ 1` are packed data of the program. -/
theorem packedData_eigenPol : PackedData 150 (300 + 1) eigenPol :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _) fun m hm ↦ eigenPol_guard ⟨m, hm⟩

/-- The 300 stored swirl rows are packed data of the program. -/
theorem packedData_eigenSw : PackedData 150 300 eigenSw :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_dataCheck (eigenSw_check ⟨m, hm⟩)

/-- The 300 stored pressure rows are packed data of the program. -/
theorem packedData_eigenPr : PackedData 150 300 eigenPr :=
  packedData_of_guardCheck (fun _ _ ↦ slot_lt _ _ _)
    fun m hm ↦ guardCheck_of_dataCheck (eigenPr_check ⟨m, hm⟩)

/-! ### The stored words against the rows -/

/-- The exact values of the words of `u1` in the columns `l ≥ 1` are within `2^-120` of the
stored radial rows of the columns `l ≥ 1`. -/
theorem abs_u1_sub_eigenRad_le (m : Fin 300) {l : Fin 150} (hl : (l : ℕ) ≠ 0) :
    |((Data.value Data.Eigenpair.u1 m l : ℚ) : ℝ) -
        ((dataArray 150 300 eigenRad m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le_of_laterDataCheck (word := Data.word Data.Eigenpair.u1)
    (fun m hm ↦ eigenRad_check ⟨m, hm⟩) m hl

/-- Column 0 of the array of the stored radial rows of the columns `l ≥ 1` is zero. -/
theorem dataArray_eigenRad_of_eq_zero (m : Fin 300) {l : Fin 150} (hl : (l : ℕ) = 0) :
    dataArray 150 300 eigenRad m l = 0 :=
  dataArray_of_laterDataCheck_of_eq_zero (word := Data.word Data.Eigenpair.u1)
    (fun m hm ↦ eigenRad_check ⟨m, hm⟩) m hl

/-- The exact values of the words of `u3` are within `2^-120` of the stored swirl rows. -/
theorem abs_u3_sub_eigenSw_le (m : Fin 300) (l : Fin 150) :
    |((Data.value Data.Eigenpair.u3 m l : ℚ) : ℝ) -
        ((dataArray 150 300 eigenSw m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le (word := Data.word Data.Eigenpair.u3)
    (fun m hm ↦ eigenSw_check ⟨m, hm⟩) m l

/-- The exact values of the words of `p` are within `2^-120` of the stored pressure rows. -/
theorem abs_p_sub_eigenPr_le (m : Fin 300) (l : Fin 150) :
    |((Data.value Data.Eigenpair.p m l : ℚ) : ℝ) -
        ((dataArray 150 300 eigenPr m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_dataArray_le (word := Data.word Data.Eigenpair.p)
    (fun m hm ↦ eigenPr_check ⟨m, hm⟩) m l

/-- The exact value of the word `(m, 0)` of `u1` is within `2^-120` of the number of the stored
row `eigenA0 m` of column 0. -/
theorem abs_u1_zero_sub_eigenA0_le (m : Fin 300) :
    |((Data.value Data.Eigenpair.u1 m 0 : ℚ) : ℝ) - firstData eigenA0 m| ≤ 1 / 2 ^ 120 :=
  abs_value_sub_signedSlot_le_of_firstDataCheck (eigenA0_check m)

/-! ### The rational arrays of the stored eigenfunction -/

/-- The radial array of `up_eig.mat` as rationals: the exact values of the words of `u1`. -/
def eigenU1 (m : Fin 300) (l : Fin 150) : ℚ := Data.value Data.Eigenpair.u1 m l

/-- The later radial array of the stored November eigenfunction as rationals: `eigenU1` with
column 0 set to zero. -/
def eigenRadArray : Fin 300 → Fin 150 → ℚ := laterRadialOf eigenU1

/-- The later polar array of the stored November eigenfunction as rationals: the stencil
`laterPolarOf` of `eigenU1`, zero in column 0. -/
def eigenPolArray : Fin (300 + 1) → Fin 150 → ℚ := laterPolarOf eigenU1

/-- The swirl array of `up_eig.mat` as rationals: the exact values of the words of `u3`. -/
def eigenSwArray (m : Fin 300) (l : Fin 150) : ℚ := Data.value Data.Eigenpair.u3 m l

/-- The pressure array of `up_eig.mat` as rationals: the exact values of the words of `p`. -/
def eigenPrArray (m : Fin 300) (l : Fin 150) : ℚ := Data.value Data.Eigenpair.p m l

/-- The radial array of the stored November eigenfunction is the real array of `eigenU1`. -/
theorem rawEigenfunction_radial :
    November.rawEigenfunction.radial = fun m l ↦ ((eigenU1 m l : ℚ) : ℝ) :=
  rfl

/-- **The later radial array of the stored November eigenfunction is rational**: it is the
real array of `eigenRadArray`. -/
theorem rawEigenfunction_laterRadial :
    November.rawEigenfunction.laterRadial = fun m l ↦ ((eigenRadArray m l : ℚ) : ℝ) :=
  laterRadial_eq_cast November.rawEigenfunction rawEigenfunction_radial

/-- **The later polar array of the stored November eigenfunction is rational**: it is the real
array of `eigenPolArray`. -/
theorem rawEigenfunction_laterPolar :
    November.rawEigenfunction.laterPolar = fun m l ↦ ((eigenPolArray m l : ℚ) : ℝ) :=
  laterPolar_eq_cast November.rawEigenfunction rawEigenfunction_radial

/-- The swirl array of the stored November eigenfunction is the real array of
`eigenSwArray`. -/
theorem rawEigenfunction_swirl :
    November.rawEigenfunction.swirl = fun m l ↦ ((eigenSwArray m l : ℚ) : ℝ) :=
  rfl

/-- The pressure array of the stored November eigenfunction is the real array of
`eigenPrArray`. -/
theorem rawEigenfunction_pressure :
    November.rawEigenfunction.pressure = fun m l ↦ ((eigenPrArray m l : ℚ) : ℝ) :=
  rfl

/-! ### The arrays against the arrays of the rows -/

/-- **The later radial array against the stored radial rows**: every entry of
`eigenRadArray - dataArray 150 300 eigenRad` is at most `2^-120` in absolute value. In column 0
both arrays are zero. -/
theorem abs_eigenRadArray_sub_le (m : Fin 300) (l : Fin 150) :
    |(((eigenRadArray - dataArray 150 300 eigenRad) m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 := by
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub]
  by_cases hl : (l : ℕ) = 0
  · have e₁ : eigenRadArray m l = 0 := ite_eq_left hl
    rw [e₁, dataArray_eigenRad_of_eq_zero m hl, Rat.cast_zero, sub_zero, abs_zero]
    positivity
  · have e₁ : eigenRadArray m l = Data.value Data.Eigenpair.u1 m l := ite_eq_right hl
    rw [e₁]
    exact abs_u1_sub_eigenRad_le m hl

/-- **The later polar array against the stored polar rows**: every entry of
`eigenPolArray - dataArray 150 (300 + 1) eigenPol` is at most `26 · 2^-120` in absolute value.
The bound is `605/24 · 2^-120 + 2^-121`: the stencil of the distance `2^-120` of the radial
array, and one half of a unit for the rounding. -/
theorem abs_eigenPolArray_sub_le (m : Fin (300 + 1)) (l : Fin 150) :
    |(((eigenPolArray - dataArray 150 (300 + 1) eigenPol) m l : ℚ) : ℝ)| ≤ 26 / 2 ^ 120 := by
  have h := abs_laterPolar_sub_dataArray_eigenPol_le packedData_eigenRad
    November.rawEigenfunction (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 120)
    (fun m l hl ↦ abs_u1_sub_eigenRad_le m hl) m l
  have e : November.rawEigenfunction.laterPolar m l = ((eigenPolArray m l : ℚ) : ℝ) :=
    congrFun (congrFun rawEigenfunction_laterPolar m) l
  rewrite [e] at h
  have e' : 605 / 24 * (1 / 2 ^ 120 : ℝ) + 1 / 2 ^ 121 = (605 / 24 + 1 / 2) / 2 ^ 120 := by
    ring
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub]
  exact h.trans ((le_of_eq e').trans
    (div_le_div_of_nonneg_right (by interval) (by positivity)))

/-- **The swirl array against the stored swirl rows**: every entry of
`eigenSwArray - dataArray 150 300 eigenSw` is at most `2^-120` in absolute value. -/
theorem abs_eigenSwArray_sub_le (m : Fin 300) (l : Fin 150) :
    |(((eigenSwArray - dataArray 150 300 eigenSw) m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 := by
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub]
  exact abs_u3_sub_eigenSw_le m l

/-- **The pressure array against the stored pressure rows**: every entry of
`eigenPrArray - dataArray 150 300 eigenPr` is at most `2^-120` in absolute value. -/
theorem abs_eigenPrArray_sub_le (m : Fin 300) (l : Fin 150) :
    |(((eigenPrArray - dataArray 150 300 eigenPr) m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 := by
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub]
  exact abs_p_sub_eigenPr_le m l

/-! ### Column 0 against the rows of one slot -/

/-- **Column 0 of the radial array against the rows `eigenA0`**: the radial coefficient
`(m, 0)` of the stored November eigenfunction is within `2^-120` of the number of the stored
row `eigenA0 m`. This is the hypothesis `hdata` of `abs_eigenExactVars_firstRadial_sub_le`. -/
theorem abs_rawEigenfunction_radial_zero_sub_firstData_le (hL : 0 < 150) (m : Fin 300) :
    |November.rawEigenfunction.radial m ⟨0, hL⟩ - firstData eigenA0 m| ≤ 1 / 2 ^ 120 :=
  abs_u1_zero_sub_eigenA0_le m

/-- **Column 0 of the overwritten polar array against the rows `eigenB0`**: the overwritten
polar coefficient `(m, 0)` of the stored November eigenfunction is within `152 · 2^-120` of the
number of the stored row `eigenB0 m`. The bound is `(2m + 4) / 4 · 2^-120 + 2^-121` with
`m ≤ 300`. This is the hypothesis `hdata` of `abs_eigenExactVars_firstPolar_sub_le`. -/
theorem abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le (hL : 0 < 150)
    (m : Fin (300 + 1)) :
    |November.rawEigenfunction.overwrittenPolar m ⟨0, hL⟩ - firstData eigenB0 m| ≤
      152 / 2 ^ 120 := by
  have h := abs_overwrittenPolar_zero_sub_firstData_eigenB0_le November.rawEigenfunction hL
    (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 120)
    (abs_rawEigenfunction_radial_zero_sub_firstData_le hL) m
  have hm' : (m : ℕ) ≤ 300 := Nat.lt_succ_iff.mp m.isLt
  have hm : ((m : ℕ) : ℝ) ≤ 300 := by exact_mod_cast hm'
  have e : (2 * ((m : ℕ) : ℝ) + 4) / 4 * (1 / 2 ^ 120) + 1 / 2 ^ 121 =
      ((2 * ((m : ℕ) : ℝ) + 4) / 4 + 1 / 2) / 2 ^ 120 := by ring
  exact h.trans ((le_of_eq e).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity)))

end NavierStokes.Nonuniqueness.Exact.EigenResidual
