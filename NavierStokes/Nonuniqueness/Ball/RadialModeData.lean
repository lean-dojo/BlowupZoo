/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodes
public import CAS.Numerics.PackedJson

/-!
# The mode tables of the packed radial evaluation

`Data/RadialModes/modes.json` (written by `Computation/Ball/radial-modes.py` from the pinned
root table) lists for each sector, in the order of the eigenvector coordinates, four rows of
integers: the family (`0` meridional, `1` azimuthal), the degree, the numerator `a` of the
refined root `α₁ = a / 2 ^ 64` (`0` for `e_z`), and the number of series terms. The refined root
is the multiple of `2 ^ -64` nearest to the exact root of the boundary function; the exact root
lies within `2 ^ -64` of it (`NavierStokes.Nonuniqueness.Ball.RadialModeIndex`). The rows are
imported as packed literals; `evenRadialMode k` and `oddRadialMode k` read mode `k`.

The parameters of the evaluation are the same for both sectors: roots on the grid `2 ^ -64`,
coefficients on `2 ^ -72`, powers on `2 ^ -240`, slots of `490` bits, coefficients of at most
`2 ^ 240` units (`natAbs_radialCoeffInt_le`), `316` powers, at most `155` series terms and tails
below `2 ^ -76`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The exponent of the grid of the refined roots. -/
abbrev radialRootExponent : ℕ := 64
/-- The fractional bits of the rounded coefficients. -/
abbrev radialCoeffBits : ℕ := 72
/-- The fractional bits of the rounded powers. -/
abbrev radialPowerBits : ℕ := 240
/-- The slot width of the packed rows. -/
abbrev radialSlotWidth : ℕ := 490
/-- The rounded coefficients are at most `2 ^ radialCoeffMagnitude` units. -/
abbrev radialCoeffMagnitude : ℕ := 240
/-- The number of powers of `s`. -/
abbrev radialPowerCount : ℕ := 316
/-- The largest number of series terms. -/
abbrev radialTermsMax : ℕ := 155
/-- The tails of the Bessel series are below `2 ^ -radialTailBits`. -/
abbrev radialTailBits : ℕ := 76

/-- The mode table of the even coordinates: rows family, degree, root numerator, terms. -/
def evenRadialTable : Binary64WordTree 4 :=
  packed_int_rows% 80 1257 (include_str "Data/RadialModes/modes.json") "even"

/-- The mode table of the odd coordinates. -/
def oddRadialTable : Binary64WordTree 4 :=
  packed_int_rows% 80 1260 (include_str "Data/RadialModes/modes.json") "odd"

/-- Entry `k` of row `r` of a mode table. -/
def radialTableEntry (t : Binary64WordTree 4) (r k : ℕ) : ℕ :=
  Nat.sub (slot 80 k (t.getNat r)) (slotBias 80)

/-- Mode `k` of a mode table. -/
def radialModeOf (t : Binary64WordTree 4) (k : ℕ) : RadialMode :=
  ⟨if radialTableEntry t 0 k = 0 then .meridional else .azimuthal, radialTableEntry t 1 k,
    radialTableEntry t 2 k, radialTableEntry t 3 k⟩

/-- Mode `k` of the even coordinates. -/
def evenRadialMode (k : ℕ) : RadialMode := radialModeOf evenRadialTable k

/-- Mode `k` of the odd coordinates. -/
def oddRadialMode (k : ℕ) : RadialMode := radialModeOf oddRadialTable k

end NavierStokes.Nonuniqueness.Ball
