/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeChecks
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeChecks

/-!
# Radial coefficient rows `150, …, 157` of component `1` of the even modes

One of the 32 shards of the same form, one component and range of rows per file. The packed literal
`evenRadialRowsC1S15` holds the rows, computed during elaboration by `computed_nat%`, and the kernel
checks them against their definition in `evenRadialRowsC1S15_spec` (`cega`).
`NavierStokes.Nonuniqueness.Ball.RadialRows.Even` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The packed coefficient rows `j = 150, …, 157` (power `2j + 1`) of
component `1` of the even modes, computed during elaboration. -/
def evenRadialRowsC1S15 : ℕ :=
  computed_nat% (packSlots (radialSlotWidth * 1257) 8 fun i ↦
    radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257 evenRadialMode 1
      (2 * (150 + i) + 1))

/-- The stored rows are the coefficient rows. -/
theorem evenRadialRowsC1S15_spec : ∀ i : Fin 8,
    slot (radialSlotWidth * 1257) i evenRadialRowsC1S15 =
      radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257 evenRadialMode 1
        (2 * (150 + i) + 1) := by
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Ball
