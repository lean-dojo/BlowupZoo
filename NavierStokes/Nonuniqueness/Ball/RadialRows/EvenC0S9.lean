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
# Radial coefficient rows `90, …, 99` of component `0` of the even modes

One of the 32 shards of the same form, one component and range of rows per file. The packed literal
`evenRadialRowsC0S9` holds the rows, computed during elaboration by `computed_nat%`, and the kernel
checks them against their definition in `evenRadialRowsC0S9_spec` (`cega`).
`NavierStokes.Nonuniqueness.Ball.RadialRows.Even` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The packed coefficient rows `j = 90, …, 99` (power `2j + 1`) of
component `0` of the even modes, computed during elaboration. -/
def evenRadialRowsC0S9 : ℕ :=
  computed_nat% (packSlots (radialSlotWidth * 1257) 10 fun i ↦
    radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257 evenRadialMode 0
      (2 * (90 + i) + 1))

/-- The stored rows are the coefficient rows. -/
theorem evenRadialRowsC0S9_spec : ∀ i : Fin 10,
    slot (radialSlotWidth * 1257) i evenRadialRowsC0S9 =
      radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1257 evenRadialMode 0
        (2 * (90 + i) + 1) := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Ball
