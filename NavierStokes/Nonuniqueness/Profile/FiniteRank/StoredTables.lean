/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.PackedLinearAlgebra

/-!
# Packed tables of stored finite-rank fields

A stored finite-rank field consists of three coefficient arrays of shape `M × L`, the radial
array `u1`, the swirl array `u3` and the pressure array `p` of the source files, each on its
own dyadic grid: entry `(m, l)` of an array is `n / 2 ^ P` with an integer numerator `n` and
the exponent `P` of that array. `StoredTables w M L` holds the numerators of each array as `M`
packed rows of `L` signed slots of `w` bits (row `m` is the radial index, slot `l` the angular
index), as `packed_int_rows%` imports them, together with the three exponents.

The numerators are the signed slots of the rows and the entries are their values on the grid
(`radialValue_eq` and its variants). `rowBoundCheck` tests, with one addition and two masks per
row, that every numerator of a row fits a signed slot of a smaller width, which bounds its
absolute value (`natAbs_radialNumerator_le` and its variants).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics FloatLib.Numerics.Interval

/-- The packed numerators of the radial, swirl and pressure arrays of one stored field, one
row of `L` signed slots of `w` bits per radial index, and the exponents of their dyadic
grids. -/
structure StoredTables (w M L : ℕ) where
  /-- The exponent of the dyadic grid of the radial array. -/
  radialPrecision : ℕ
  /-- The exponent of the dyadic grid of the swirl array. -/
  swirlPrecision : ℕ
  /-- The exponent of the dyadic grid of the pressure array. -/
  pressurePrecision : ℕ
  /-- The rows of the radial numerators. -/
  radial : Binary64WordTree M
  /-- The rows of the swirl numerators. -/
  swirl : Binary64WordTree M
  /-- The rows of the pressure numerators. -/
  pressure : Binary64WordTree M

namespace StoredTables

variable {w M L : ℕ} (T : StoredTables w M L)

/-! ### Numerators and values -/

/-- The numerator of the radial entry `(m, l)`. -/
def radialNumerator (m : Fin M) (l : Fin L) : ℤ := signedSlot w l (T.radial.get m)

/-- The numerator of the swirl entry `(m, l)`. -/
def swirlNumerator (m : Fin M) (l : Fin L) : ℤ := signedSlot w l (T.swirl.get m)

/-- The numerator of the pressure entry `(m, l)`. -/
def pressureNumerator (m : Fin M) (l : Fin L) : ℤ := signedSlot w l (T.pressure.get m)

/-- The radial entry `(m, l)` on its dyadic grid. -/
def radialValue (m : Fin M) (l : Fin L) : ℚ :=
  BinaryGrid.toRat T.radialPrecision (T.radialNumerator m l)

/-- The swirl entry `(m, l)` on its dyadic grid. -/
def swirlValue (m : Fin M) (l : Fin L) : ℚ :=
  BinaryGrid.toRat T.swirlPrecision (T.swirlNumerator m l)

/-- The pressure entry `(m, l)` on its dyadic grid. -/
def pressureValue (m : Fin M) (l : Fin L) : ℚ :=
  BinaryGrid.toRat T.pressurePrecision (T.pressureNumerator m l)

/-- A stored radial value is its signed numerator divided by its binary precision scale. -/
theorem radialValue_eq (m : Fin M) (l : Fin L) :
    T.radialValue m l = T.radialNumerator m l / 2 ^ T.radialPrecision :=
  FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div _ _

/-- A stored swirl value is its signed numerator divided by its binary precision scale. -/
theorem swirlValue_eq (m : Fin M) (l : Fin L) :
    T.swirlValue m l = T.swirlNumerator m l / 2 ^ T.swirlPrecision :=
  FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div _ _

/-- A stored pressure value is its signed numerator divided by its binary precision scale. -/
theorem pressureValue_eq (m : Fin M) (l : Fin L) :
    T.pressureValue m l = T.pressureNumerator m l / 2 ^ T.pressurePrecision :=
  FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div _ _

/-! ### Numerator bounds -/

/-- Row `m` of the radial, swirl and pressure arrays has every numerator in a signed slot of
`gr`, `gs` and `gp` bits respectively. -/
def rowBoundCheck (gr gs gp : ℕ) (m : Fin M) : Bool :=
  signedGuardCheck w gr L (T.radial.get m) && signedGuardCheck w gs L (T.swirl.get m) &&
    signedGuardCheck w gp L (T.pressure.get m)

variable {T} {gr gs gp : ℕ} {m : Fin M}

/-- A passing row guard bounds every radial numerator by the radial guard bias when the guard is
narrower than the slot. -/
theorem natAbs_radialNumerator_le (hg : gr < w) (h : T.rowBoundCheck gr gs gp m = true)
    (l : Fin L) : (T.radialNumerator m l).natAbs ≤ slotBias gr := by
  simp only [rowBoundCheck, Bool.and_eq_true] at h
  exact natAbs_signedSlot_le_of_signedGuardCheck hg h.1.1 l.isLt

/-- A passing row guard bounds every swirl numerator by the swirl guard bias when the guard is
narrower than the slot. -/
theorem natAbs_swirlNumerator_le (hg : gs < w) (h : T.rowBoundCheck gr gs gp m = true)
    (l : Fin L) : (T.swirlNumerator m l).natAbs ≤ slotBias gs := by
  simp only [rowBoundCheck, Bool.and_eq_true] at h
  exact natAbs_signedSlot_le_of_signedGuardCheck hg h.1.2 l.isLt

/-- A passing row guard bounds every pressure numerator by the pressure guard bias when the guard is
narrower than the slot. -/
theorem natAbs_pressureNumerator_le (hg : gp < w) (h : T.rowBoundCheck gr gs gp m = true)
    (l : Fin L) : (T.pressureNumerator m l).natAbs ≤ slotBias gp := by
  simp only [rowBoundCheck, Bool.and_eq_true] at h
  exact natAbs_signedSlot_le_of_signedGuardCheck hg h.2 l.isLt

end StoredTables

end NavierStokes.Nonuniqueness.FiniteRank
