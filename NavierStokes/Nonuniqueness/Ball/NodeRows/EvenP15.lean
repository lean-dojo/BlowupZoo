/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RadialNodeValues
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.RadialNodeValues

/-!
# Radial factors of the even modes at the nodes of panel `15`

One of the 24 shards of the same form, one panel per file. The packed literal `evenNodeRowsP15`
holds the rows, read from a data file by `precomputed%`, and the kernel checks them against their
definition in `evenNodeRowsP15_spec` (`cega`), with the side check `evenNodeRowsP15_pos`.
`NavierStokes.Nonuniqueness.Ball.NodeRows.Even` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The widened rounded rows of components `0` and `1` of the even modes at the `32` nodes of
panel `15` (row `2 i + c`), computed beforehand by compiled code and read from their data
file by `precomputed%`. -/
def evenNodeRowsP15 : ℕ := precomputed% 2111742 0x0cbfe153d6bb9799
  computed_nat% (packSlots (210 * 1257) 64 fun r ↦
    nodeRowCert (evenRadialNodeValue (r % 2) 15 (r / 2) % 2 ^ (80 * 1257)) 1257)

/-- The stored rows are the certified widened rows. -/
theorem evenNodeRowsP15_spec : ∀ r : Fin 64,
    slot (210 * 1257) r evenNodeRowsP15 =
      nodeRowCert (evenRadialNodeValue (r % 2) 15 (r / 2) % 2 ^ (80 * 1257)) 1257 := by
  cega [fast, batch := 8]

/-- No stored row is zero, so every guard passed. -/
theorem evenNodeRowsP15_pos : ∀ r : Fin 64, 0 < slot (210 * 1257) r evenNodeRowsP15 := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
