/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A33
public import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.ExactCert.Ball.Rows.A33
public meta import NavierStokes.Nonuniqueness.Ball.QTables.GRowDefs

/-!
# The radial combinations of `Q_33` of the November matrix at panels `16` to `23`

## Motivation

What are the sums `∑ₘ qₘₙ cos((2m+1) π x / 64)` of the coefficients of `Q_33` at the `256`
quadrature nodes `x` of these panels, for the `150` angular modes `n`?

## The idea

Level 8's program `gNodeRowWith` adds the `300` coefficient rows of the entry, each times the
weighted radial mode at the node, in one packed row, and rounds to the grid `2⁻⁵⁴`. The rows of
the `256` nodes are computed during elaboration and the kernel computes them again.

## Main results

* `gRowsS5H2`, `gRowsS5H2_spec`, `gRowsS5H2_high` (one example, the November `Q`).

## Relations

`gNodeRowWith`, `gHighMask` are level 8's (`Ball/QTables/GRowDefs.lean`); the rows are those of
`Rows/A33.lean`. `Nodes.lean` collects the shards.

## What stays open

Nothing beyond the two checks. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The rows of the radial combinations of `Q_33` at the `256` nodes of panels `16` to
`23` (row `32 (p - 16) + i`), computed during elaboration. -/
def gRowsS5H2 : ℕ :=
  computed_nat% (packSlots (136 * 150) 256 fun r ↦
    gNodeRowWith (wideRows wideA33) 0 (8 * 2 + r / 32) (r % 32))

/-- The stored rows are the radial combinations. -/
theorem gRowsS5H2_spec : ∀ r : Fin 256, slot (136 * 150) r gRowsS5H2 =
    gNodeRowWith (wideRows wideA33) 0 (8 * 2 + r / 32) (r % 32) := by
  cega [fast, batch := 256]

/-- Every slot of every stored row lies below `2 ^ 64`. -/
theorem gRowsS5H2_high : ∀ r : Fin 256,
    Nat.land (slot (136 * 150) r gRowsS5H2) gHighMask = 0 := by
  cega [fast, batch := 256]

end NavierStokes.Nonuniqueness.Exact.November
