/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QTables.NodeWeights
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QTables.NodeWeights

/-!
# Weighted radial modes of the compensation entries at nodes `16` to `31` of panel `10`

One of the 48 shards of the same form, one half of a panel per file. The packed literal
`rhoRowsP10H1` holds the rows, read from a data file by `precomputed%`, and the kernel checks them
against their definition in `rhoRowsP10H1_spec` (`cega`).
`NavierStokes.Nonuniqueness.Ball.QTables.RhoRows` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The weighted radial modes of both types at nodes `16 + j`, `j < 16`, of panel `10`
(row `2 j + t`, slot `m`), precomputed (`precomputed%`). -/
def rhoRowsP10H1 : ℕ := precomputed% 98400 0xada40e7de64afe53
  computed_nat% (packSlots (82 * 300) 32 fun r ↦
    packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m 10 (16 + r / 2)))

/-- The stored rows are the weighted radial modes. -/
theorem rhoRowsP10H1_spec : ∀ r : Fin 32,
    slot (82 * 300) r rhoRowsP10H1 =
      packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m 10 (16 + r / 2)) := by
  cega [fast, batch := 4]

end NavierStokes.Nonuniqueness.Ball
