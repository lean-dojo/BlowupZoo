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
# Radial factors of the odd modes at the nodes of panel `19`

One of the 24 shards of the same form, one panel per file. The packed literal `oddNodeRowsP19` holds
the rows, read from a data file by `precomputed%`, and the kernel checks them against their
definition in `oddNodeRowsP19_spec` (`cega`), with the side check `oddNodeRowsP19_pos`.
`NavierStokes.Nonuniqueness.Ball.NodeRows.Odd` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The widened rounded rows of components `0` and `1` of the odd modes at the `32` nodes of
panel `19` (row `2 i + c`), computed beforehand by compiled code and read from their data
file by `precomputed%`. -/
def oddNodeRowsP19 : ℕ := precomputed% 2116782 0x44fd0a934f746150
  computed_nat% (packSlots (210 * 1260) 64 fun r ↦
    nodeRowCert (oddRadialNodeValue (r % 2) 19 (r / 2) % 2 ^ (80 * 1260)) 1260)

/-- The stored rows are the certified widened rows. -/
theorem oddNodeRowsP19_spec : ∀ r : Fin 64,
    slot (210 * 1260) r oddNodeRowsP19 =
      nodeRowCert (oddRadialNodeValue (r % 2) 19 (r / 2) % 2 ^ (80 * 1260)) 1260 := by
  cega [fast, batch := 8]

/-- No stored row is zero, so every guard passed. -/
theorem oddNodeRowsP19_pos : ∀ r : Fin 64, 0 < slot (210 * 1260) r oddNodeRowsP19 := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
