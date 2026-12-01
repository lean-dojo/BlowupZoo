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
# Radial factors of the even modes at the nodes of panel `12`

One of the 24 shards of the same form, one panel per file. The packed literal `evenNodeRowsP12`
holds the rows, read from a data file by `precomputed%`, and the kernel checks them against their
definition in `evenNodeRowsP12_spec` (`cega`), with the side check `evenNodeRowsP12_pos`.
`NavierStokes.Nonuniqueness.Ball.NodeRows.Even` reads the rows of all shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The widened rounded rows of components `0` and `1` of the even modes at the `32` nodes of
panel `12` (row `2 i + c`), computed beforehand by compiled code and read from their data
file by `precomputed%`. -/
def evenNodeRowsP12 : ℕ := precomputed% 2111742 0x069d351740f1f6bb
  computed_nat% (packSlots (210 * 1257) 64 fun r ↦
    nodeRowCert (evenRadialNodeValue (r % 2) 12 (r / 2) % 2 ^ (80 * 1257)) 1257)

/-- The stored rows are the certified widened rows. -/
theorem evenNodeRowsP12_spec : ∀ r : Fin 64,
    slot (210 * 1257) r evenNodeRowsP12 =
      nodeRowCert (evenRadialNodeValue (r % 2) 12 (r / 2) % 2 ^ (80 * 1257)) 1257 := by
  cega [fast, batch := 8]

/-- No stored row is zero, so every guard passed. -/
theorem evenNodeRowsP12_pos : ∀ r : Fin 64, 0 < slot (210 * 1257) r evenNodeRowsP12 := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
