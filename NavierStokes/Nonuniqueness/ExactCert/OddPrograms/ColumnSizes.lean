/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel
public import CAS.Numerics.Tactic
public import CAS.Numerics.NatLiteral
import Mathlib.Tactic.IntervalCases

-- Compiled producers used by nat_literal% while elaborating the stored sizes.
meta import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRows -- shake: keep
meta import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowKernel -- shake: keep

/-!
# The sizes of the stored angular rows, column by column

## Motivation

The budget in `β` of a series of a field is a sum over the angular columns of the mass of the
first stage of the column times the size of its angular row: the sum of the absolute values of
the coefficients in `θ` of the row. One size for all columns of a family is far too large for
the columns of low index, which carry most of the mass. How large is the row of each column, as
a number that the kernel has checked?

## The idea

The stored row of a column holds its entries on the grid `2^-80`, each within half a unit of the
exact entry. So the sum of the absolute values of the stored entries, plus half a unit for each
of the 601 slots (1401 for the profile), bounds the size of the exact row on that grid. Lean
computes the sums of a family when this module is elaborated (`nat_literal%`), and the kernel
compares every stored number with the sum of its row.

## Main results

* `oddColumnSizeOf κ l`, `profileColumnSizeOf κ l` (definitions): the sum of the absolute values
  of the slots of the stored row plus `301`, plus `701` for the profile.
* `oddColumnSizes‹κ›`, `profileColumnSizes‹κ›` (one example each: the 13 families of the odd
  fields with 150 columns, the 7 families of the profile with 350 columns): the stored sizes,
  with the kernel checks `…_check`.
* `oddColumnSize f l`, `profileColumnSize f l`, `oddColumnSizes_check`,
  `profileColumnSizes_check`: the stored size of a row, and the checks for every family.

## Relations

SymLean's `zAbsSum` on the signed row `zOfBiased` (`Exact/Transport/RowPrograms.lean`) is the
sum of the absolute values of the slots of a row whose entries are below the guard of the size
tests `oddLam_size` (`AngularSizes.lean`) and `November.opLamP_size`
(`ExactCert/OperatorRows/LamSizes.lean`), which bound the rows of a family by one number. The
stored rows are `oddLam` (`AngularRows.lean`) and `November.opLamP`
(`ExactCert/OperatorRows/RowKernel.lean`); their distance from the exact rows is
`angularNear_of_base_eq` (`AngularNear.lean`). That the stored sizes bound the sizes of the
exact rows is in `ColumnSizeSound.lean`; the masses of the data rows read them
(`DataMasses‹j›.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.November (opLamP)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased)

/-- The size of the stored angular row of the family `κ` and the column `l` of the odd fields: the
sum of the absolute values of its 601 slots, plus `301` for the rounding of the entries, half a unit
of the grid each. -/
def oddColumnSizeOf (κ l : ℕ) : ℕ :=
  Nat.add
    (zAbsSum 224 601 (zOfBiased 224 601 (slotLookup (224 * 601) 0 8 (oddLam κ) l)))
    301

/-- The size of the stored angular row of the family `κ` and the column `l` of the profile: the sum
of the absolute values of its 1401 slots, plus `701` for the rounding of the entries, half a unit of
the grid each. -/
def profileColumnSizeOf (κ l : ℕ) : ℕ :=
  Nat.add
    (zAbsSum 224 1401 (zOfBiased 224 1401 (slotLookup (224 * 1401) 0 9 (opLamP κ) l)))
    701

/-- The sizes of the 150 stored rows of the family `0` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes0 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 0))

/-- The sizes of the 150 stored rows of the family `1` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes1 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 1))

/-- The sizes of the 150 stored rows of the family `2` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes2 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 2))

/-- The sizes of the 150 stored rows of the family `3` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes3 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 3))

/-- The sizes of the 150 stored rows of the family `4` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes4 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 4))

/-- The sizes of the 150 stored rows of the family `5` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes5 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 5))

/-- The sizes of the 150 stored rows of the family `6` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes6 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 6))

/-- The sizes of the 150 stored rows of the family `7` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes7 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 7))

/-- The sizes of the 150 stored rows of the family `8` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes8 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 8))

/-- The sizes of the 150 stored rows of the family `9` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes9 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 9))

/-- The sizes of the 150 stored rows of the family `10` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes10 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 10))

/-- The sizes of the 150 stored rows of the family `11` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes11 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 11))

/-- The sizes of the 150 stored rows of the family `12` of the odd fields, side by side in slots of
128 bits. -/
def oddColumnSizes12 : ℕ :=
  nat_literal% (packSlots 128 150 (oddColumnSizeOf 12))

/-- The stored sizes of the family `κ < 13` of the odd fields; `0` past the last family. -/
def oddColumnSizes (κ : ℕ) : ℕ :=
  List.getD [oddColumnSizes0, oddColumnSizes1, oddColumnSizes2, oddColumnSizes3,
    oddColumnSizes4, oddColumnSizes5, oddColumnSizes6, oddColumnSizes7,
    oddColumnSizes8, oddColumnSizes9, oddColumnSizes10, oddColumnSizes11,
    oddColumnSizes12] κ 0

/-- The stored size of the angular row of the family `f` and the column `l` of the odd fields, on
the grid `2^-80`. -/
def oddColumnSize (f l : ℕ) : ℕ := slot 128 l (oddColumnSizes f)

/-- Every stored size of the family `0` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes0_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 0 l) (slot 128 l oddColumnSizes0)) =
      true := by
  cega

/-- Every stored size of the family `1` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes1_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 1 l) (slot 128 l oddColumnSizes1)) =
      true := by
  cega

/-- Every stored size of the family `2` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes2_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 2 l) (slot 128 l oddColumnSizes2)) =
      true := by
  cega

/-- Every stored size of the family `3` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes3_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 3 l) (slot 128 l oddColumnSizes3)) =
      true := by
  cega

/-- Every stored size of the family `4` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes4_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 4 l) (slot 128 l oddColumnSizes4)) =
      true := by
  cega

/-- Every stored size of the family `5` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes5_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 5 l) (slot 128 l oddColumnSizes5)) =
      true := by
  cega

/-- Every stored size of the family `6` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes6_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 6 l) (slot 128 l oddColumnSizes6)) =
      true := by
  cega

/-- Every stored size of the family `7` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes7_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 7 l) (slot 128 l oddColumnSizes7)) =
      true := by
  cega

/-- Every stored size of the family `8` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes8_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 8 l) (slot 128 l oddColumnSizes8)) =
      true := by
  cega

/-- Every stored size of the family `9` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes9_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 9 l) (slot 128 l oddColumnSizes9)) =
      true := by
  cega

/-- Every stored size of the family `10` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes10_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 10 l) (slot 128 l oddColumnSizes10)) =
      true := by
  cega

/-- Every stored size of the family `11` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes11_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 11 l) (slot 128 l oddColumnSizes11)) =
      true := by
  cega

/-- Every stored size of the family `12` of the odd fields is at least the size of its row: a kernel
check. -/
theorem oddColumnSizes12_check :
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf 12 l) (slot 128 l oddColumnSizes12)) =
      true := by
  cega

/-- **Every stored size of the odd fields is at least the size of its row**, for the 13 families and
the 150 columns: the kernel checks of the families. -/
theorem oddColumnSizes_check : ∀ κ < 13,
    natAll 150 (fun l ↦ Nat.ble (oddColumnSizeOf κ l) (oddColumnSize κ l)) = true := by
  intro κ hκ
  interval_cases κ
  exacts [oddColumnSizes0_check, oddColumnSizes1_check, oddColumnSizes2_check,
    oddColumnSizes3_check, oddColumnSizes4_check, oddColumnSizes5_check,
    oddColumnSizes6_check, oddColumnSizes7_check, oddColumnSizes8_check,
    oddColumnSizes9_check, oddColumnSizes10_check, oddColumnSizes11_check,
    oddColumnSizes12_check]

/-- The sizes of the 350 stored rows of the family `0` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes0 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 0))

/-- The sizes of the 350 stored rows of the family `1` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes1 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 1))

/-- The sizes of the 350 stored rows of the family `2` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes2 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 2))

/-- The sizes of the 350 stored rows of the family `3` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes3 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 3))

/-- The sizes of the 350 stored rows of the family `4` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes4 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 4))

/-- The sizes of the 350 stored rows of the family `5` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes5 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 5))

/-- The sizes of the 350 stored rows of the family `6` of the profile, side by side in slots of 128
bits. -/
def profileColumnSizes6 : ℕ :=
  nat_literal% (packSlots 128 350 (profileColumnSizeOf 6))

/-- The stored sizes of the family `κ < 7` of the profile; `0` past the last family. -/
def profileColumnSizes (κ : ℕ) : ℕ :=
  List.getD [profileColumnSizes0, profileColumnSizes1, profileColumnSizes2,
    profileColumnSizes3, profileColumnSizes4, profileColumnSizes5,
    profileColumnSizes6] κ 0

/-- The stored size of the angular row of the family `f` and the column `l` of the profile, on the
grid `2^-80`. -/
def profileColumnSize (f l : ℕ) : ℕ := slot 128 l (profileColumnSizes f)

/-- Every stored size of the family `0` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes0_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 0 l) (slot 128 l profileColumnSizes0)) =
      true := by
  cega

/-- Every stored size of the family `1` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes1_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 1 l) (slot 128 l profileColumnSizes1)) =
      true := by
  cega

/-- Every stored size of the family `2` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes2_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 2 l) (slot 128 l profileColumnSizes2)) =
      true := by
  cega

/-- Every stored size of the family `3` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes3_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 3 l) (slot 128 l profileColumnSizes3)) =
      true := by
  cega

/-- Every stored size of the family `4` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes4_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 4 l) (slot 128 l profileColumnSizes4)) =
      true := by
  cega

/-- Every stored size of the family `5` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes5_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 5 l) (slot 128 l profileColumnSizes5)) =
      true := by
  cega

/-- Every stored size of the family `6` of the profile is at least the size of its row: a kernel
check. -/
theorem profileColumnSizes6_check :
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf 6 l) (slot 128 l profileColumnSizes6)) =
      true := by
  cega

/-- **Every stored size of the profile is at least the size of its row**, for the 7 families and the
350 columns: the kernel checks of the families. -/
theorem profileColumnSizes_check : ∀ κ < 7,
    natAll 350 (fun l ↦ Nat.ble (profileColumnSizeOf κ l) (profileColumnSize κ l)) = true := by
  intro κ hκ
  interval_cases κ
  exacts [profileColumnSizes0_check, profileColumnSizes1_check, profileColumnSizes2_check,
    profileColumnSizes3_check, profileColumnSizes4_check, profileColumnSizes5_check,
    profileColumnSizes6_check]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
