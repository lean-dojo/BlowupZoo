/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.EigenParts
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenArrays
import FloatLib.Tactic.Interval

/-!
# The stored rows of the November eigenfunction are near the raw eigenfunction

## Motivation

The two bridges of the raw eigenfunction in the row checks of the fields `F_j` of (4.57) of
arXiv:2509.25116v3 (p. 40) have one hypothesis, `EigenRowsNear`: the stored rows are within
`2⁻¹⁰⁰` of the coefficients of the raw eigenfunction. Does it hold?

## The idea

Yes. The certificate of (4.66) has it with sharper bounds
(`ExactCert/EigenResidual/EigenArrays.lean`): the later radial and the swirl array are within
`2⁻¹²⁰` of the arrays of their rows, the later polar array within `26 · 2⁻¹²⁰`, column `0` of
the radial array within `2⁻¹²⁰` of the rows `eigenA0`, and column `0` of the overwritten polar
array within `152 · 2⁻¹²⁰` of the rows `eigenB0`. An entry of the array of packed rows is the
signed slot over `2¹²⁰` (`cast_dataArray`), which is the form of `EigenRowsNear`, and each of
the five bounds is below `2⁻¹⁰⁰`.

## Main results

* `eigenRowsNear` (one example, the November eigenfunction): `EigenRowsNear`.

## Relations

`EigenRowsNear` (`ExactCert/ForcingGram/EigenParts.lean`); `abs_eigenRadArray_sub_le`,
`abs_eigenPolArray_sub_le`, `abs_eigenSwArray_sub_le`, `rawEigenfunction_laterRadial`,
`rawEigenfunction_laterPolar`, `rawEigenfunction_swirl`,
`abs_rawEigenfunction_radial_zero_sub_firstData_le`,
`abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le`
(`ExactCert/EigenResidual/EigenArrays.lean`); `Residual.dataArray`, `Residual.cast_dataArray`
(`ExactCert/Residual/DataRows.lean`). With `eigenRowsNear` the theorem
`even_forcing_le_of_mass_of_near` (`ExactCert/ForcingGram/Final.lean`) has the mass of the raw
eigenfunction as its only hypothesis, and `even_forcing_le`
(`ExactCert/ForcingGram/EvenForcingBound.lean`) has none.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.EigenResidual NavierStokes.Nonuniqueness.Exact.Residual

/-- **The stored rows of the November eigenfunction are within `2⁻¹⁰⁰` of the raw
eigenfunction**: the five parts of `EigenRowsNear`, each from the bound of the certificate of
(4.66) for its array (`2⁻¹²⁰`, `26 · 2⁻¹²⁰`, `2⁻¹²⁰`, `2⁻¹²⁰`, `152 · 2⁻¹²⁰`). -/
theorem eigenRowsNear : EigenRowsNear := by
  unfold EigenRowsNear
  refine ⟨fun m l ↦ ?_, fun m l ↦ ?_, fun m l ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  -- the later radial array against the rows `eigenRad`
  · have h := abs_eigenRadArray_sub_le m l
    rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, cast_dataArray] at h
    rw [congrFun (congrFun rawEigenfunction_laterRadial m) l]
    exact h.trans (by interval)
  -- the later polar array against the rows `eigenPol`
  · have h := abs_eigenPolArray_sub_le m l
    rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, cast_dataArray] at h
    rw [congrFun (congrFun rawEigenfunction_laterPolar m) l]
    exact h.trans (by interval)
  -- the swirl array against the rows `eigenSw`
  · have h := abs_eigenSwArray_sub_le m l
    rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, cast_dataArray] at h
    rw [congrFun (congrFun rawEigenfunction_swirl m) l]
    exact h.trans (by interval)
  -- column `0` of the radial and of the overwritten polar array
  · exact (abs_rawEigenfunction_radial_zero_sub_firstData_le (by norm_num) m).trans
      (by interval)
  · exact (abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le (by norm_num) m).trans
      (by interval)

end NavierStokes.Nonuniqueness.Exact.November
