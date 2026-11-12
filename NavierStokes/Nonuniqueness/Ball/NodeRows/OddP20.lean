/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RadialNodeValues

/-!
# Radial factors of the odd modes at the nodes of panel `20`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The widened rounded rows of components `0` and `1` of the odd modes at the `32` nodes of
panel `20` (row `2 i + c`), computed during elaboration. -/
def oddNodeRowsP20 : ℕ :=
  computed_nat% (packSlots (210 * 1260) 64 fun r ↦
    nodeRowCert (oddRadialNodeValue (r % 2) 20 (r / 2) % 2 ^ (80 * 1260)) 1260)

/-- The stored rows are the certified widened rows. -/
theorem oddNodeRowsP20_spec : ∀ r : Fin 64,
    slot (210 * 1260) r oddNodeRowsP20 =
      nodeRowCert (oddRadialNodeValue (r % 2) 20 (r / 2) % 2 ^ (80 * 1260)) 1260 := by
  cega [fast, batch := 8]

/-- No stored row is zero, so every guard passed. -/
theorem oddNodeRowsP20_pos : ∀ r : Fin 64, 0 < slot (210 * 1260) r oddNodeRowsP20 := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
