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
# Weighted radial modes of the compensation entries at nodes `0` to `15` of panel `12`

One of the 48 shards of the same form, one half of a panel per file. The packed literal
`rhoRowsP12H0` holds the rows, read from a data file by `precomputed%`, and the kernel checks them
against their definition in `rhoRowsP12H0_spec` (`cega`).
`NavierStokes.Nonuniqueness.Ball.QTables.RhoRows` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The weighted radial modes of both types at nodes `0 + j`, `j < 16`, of panel `12`
(row `2 j + t`, slot `m`), precomputed (`precomputed%`). -/
def rhoRowsP12H0 : ℕ := precomputed% 98400 0xa8bdaac22715a18c
  computed_nat% (packSlots (82 * 300) 32 fun r ↦
    packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m 12 (0 + r / 2)))

/-- The stored rows are the weighted radial modes. -/
theorem rhoRowsP12H0_spec : ∀ r : Fin 32,
    slot (82 * 300) r rhoRowsP12H0 =
      packSlots 82 300 fun m ↦ encodeSlot 82 (rhoWeighted (r % 2) m 12 (0 + r / 2)) := by
  cega [fast, batch := 4]

end NavierStokes.Nonuniqueness.Ball
