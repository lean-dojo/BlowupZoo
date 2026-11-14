/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The even table kernel at nodes `0` to `7` of panel `19`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 19 0 6081 0xb3c0d940ee6352eb

even_table_node 19 1 6081 0x89d9d7e79adfc004

even_table_node 19 2 6081 0xc0fd153f4bab467d

even_table_node 19 3 6081 0x2999119a3dd4bee4

even_table_node 19 4 6081 0x54c6332acbaa4aee

even_table_node 19 5 6081 0x74fb25ad1613f85b

even_table_node 19 6 6081 0x794ee88452a8ceaa

even_table_node 19 7 6081 0x442b1272e4571c0e

end NavierStokes.Nonuniqueness.Ball
