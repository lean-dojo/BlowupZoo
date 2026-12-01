/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientConvRowDefs
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientConvRowDefs -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The stored rounded conversion rows

The rounded conversion rows of the radial and polar kinds for `L = 150` in slots of width `232`,
`150` rows of `151` slots each (`gradConvRho0`, `gradConvRho2`), are within `1/2` of `2^110` times
the exact conversion coefficients and bounded by `2^116` (`gradConvRowsSound`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The stored rounded rows of the radial kind. -/
def gradConvLiteral0 : ℕ := nat_literal% (packSlots (232 * 151) 150 (gradConvRowBuild 232 0))

/-- The stored rounded rows of the polar kind. -/
def gradConvLiteral2 : ℕ := nat_literal% (packSlots (232 * 151) 150 (gradConvRowBuild 232 2))

/-- The rounded row of the radial kind and index `l`. -/
def gradConvRho0 (l : ℕ) : ℕ := slot (232 * 151) l gradConvLiteral0

/-- The rounded row of the polar kind and index `l`. -/
def gradConvRho2 (l : ℕ) : ℕ := slot (232 * 151) l gradConvLiteral2

set_option maxRecDepth 100000 in
/-- The stored 232-bit radial and polar conversion rows pass all coefficient checks with numerator
bound `2^116`. -/
theorem gradConvRowCheck : convRowCheck 232 (2 ^ 116) gradConvRho0 gradConvRho2 = true := by
  decide +kernel

/-- The stored 150-mode radial and polar conversion rows have half-unit rounding error at scale
`2^110` and numerator bound `2^116`. -/
theorem gradConvRowsSound : ConvRowsSound 150 232 (2 ^ 116) gradConvRho0 gradConvRho2 :=
  convRowsSound_of_check
    (fun _ _ ↦ by rw [show 232 * (150 + 1) = 232 * 151 from rfl]; exact slot_lt _ _ _)
    (fun _ _ ↦ by rw [show 232 * (150 + 1) = 232 * 151 from rfl]; exact slot_lt _ _ _)
    gradConvRowCheck

end NavierStokes.Nonuniqueness.FiniteRank
