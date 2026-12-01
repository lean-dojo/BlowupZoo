/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs

/-!
# Radial combinations of entry `5` at panels `16` to `23`

One of the 18 shards of the same form, one entry and range of panels per file. The packed literal
`gNodeRowsS5H2` holds the rows, computed during elaboration by `computed_nat%`, and the kernel
checks them against their definition in `gNodeRowsS5H2_spec` (`cega`), with the side check
`gNodeRowsS5H2_high`. `NavierStokes.Nonuniqueness.Ball.QTables.GRows` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rows `gNodeRow 5 p i` at the `256` nodes of panels `16` to `23`
(row `32 (p - 16) + i`), computed during elaboration. -/
def gNodeRowsS5H2 : ℕ :=
  computed_nat% (packSlots (136 * 150) 256 fun r ↦
    gNodeRowWith (qRowsWide 5) 5 (16 + r / 32) (r % 32))

/-- The stored rows are the radial combinations. -/
theorem gNodeRowsS5H2_spec : ∀ r : Fin 256,
    slot (136 * 150) r gNodeRowsS5H2 = gNodeRowWith (qRowsWide 5) 5 (16 + r / 32) (r % 32) := by
  cega [fast, batch := 256]

/-- Every slot of every stored row lies below `2 ^ 64`. -/
theorem gNodeRowsS5H2_high : ∀ r : Fin 256,
    Nat.land (slot (136 * 150) r gNodeRowsS5H2) gHighMask = 0 := by
  cega [fast, batch := 256]

end NavierStokes.Nonuniqueness.Ball
