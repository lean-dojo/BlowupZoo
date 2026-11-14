/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialModeChecks
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeChecks

/-!
# Radial coefficient rows `120, …, 129` of component `1` of the odd modes
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The packed coefficient rows `j = 120, …, 129` (power `2j`) of
component `1` of the odd modes, computed during elaboration. -/
def oddRadialRowsC1S12 : ℕ :=
  computed_nat% (packSlots (radialSlotWidth * 1260) 10 fun i ↦
    radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260 oddRadialMode 1
      (2 * (120 + i)))

/-- The stored rows are the coefficient rows. -/
theorem oddRadialRowsC1S12_spec : ∀ i : Fin 10,
    slot (radialSlotWidth * 1260) i oddRadialRowsC1S12 =
      radialCoeffRow radialRootExponent radialCoeffBits radialSlotWidth 1260 oddRadialMode 1
        (2 * (120 + i)) := by
  cega [fast, batch := 10]

end NavierStokes.Nonuniqueness.Ball
