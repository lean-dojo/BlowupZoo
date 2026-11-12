/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.RadialNodes
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QGram.RadialNodes

/-!
# Radial factors of the even modes at the nodes of panel `10` of the Gram rule
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The rounded radial values of components `0` and `1` of the even modes at the `32` nodes of
panel `10` of the rule with `40` panels (row `2 i + c`), computed during elaboration. -/
def evenGramNodesP10 : ℕ :=
  computed_nat% (packSlots (80 * 1257) 64 fun r ↦
    evenRadialValueAt (r % 2) (gramNodeU 10 (r / 2)) (gramNodeV 40 (r / 2)) % 2 ^ (80 * 1257))

/-- The stored rows are the rounded radial values. -/
theorem evenGramNodesP10_spec : ∀ r : Fin 64,
    slot (80 * 1257) r evenGramNodesP10 =
      evenRadialValueAt (r % 2) (gramNodeU 10 (r / 2))
        (gramNodeV 40 (r / 2)) % 2 ^ (80 * 1257) := by
  cega [fast, batch := 8]

end NavierStokes.Nonuniqueness.Ball
