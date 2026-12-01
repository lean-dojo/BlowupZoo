/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.RadialNodes
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.RadialNodes

/-!
# Radial factors of the even modes at the nodes of panel `32` of the Gram rule

One of the 40 shards of the same form, one panel per file. The packed literal `evenGramNodesP32`
holds the rows, read from a data file by `precomputed%`, and the kernel checks them against their
definition in `evenGramNodesP32_spec` (`cega`).
`NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G0`,
`NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G1`,
`NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G2` and
`NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G3` use them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rounded radial values of components `0` and `1` of the even modes at the `32` nodes of
panel `32` of the rule with `40` panels (row `2 i + c`), computed beforehand by compiled
code and read from their data file by `precomputed%`. -/
def evenGramNodesP32 : ℕ := precomputed% 804480 0xb0d4a95c1c0ba49c
  computed_nat% (packSlots (80 * 1257) 64 fun r ↦
    evenRadialValueAt (r % 2) (gramNodeU 32 (r / 2)) (gramNodeV 40 (r / 2)) % 2 ^ (80 * 1257))

/-- The stored rows are the rounded radial values. -/
theorem evenGramNodesP32_spec : ∀ r : Fin 64,
    slot (80 * 1257) r evenGramNodesP32 =
      evenRadialValueAt (r % 2) (gramNodeU 32 (r / 2))
        (gramNodeV 40 (r / 2)) % 2 ^ (80 * 1257) := by
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Ball
