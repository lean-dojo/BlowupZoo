/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP4

/-!
# The even table kernel at nodes `0` to `7` of panel `4`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 4 0 6081 0x548dd05842fe4fe0

even_table_node 4 1 6081 0x9cf2e788052182c8

even_table_node 4 2 6081 0x4ee42d8b37fbff04

even_table_node 4 3 6081 0xa81669439996cc76

even_table_node 4 4 6081 0xececf7e646dfc7a3

even_table_node 4 5 6081 0xf9de2e9f3e04c935

even_table_node 4 6 6081 0x579e748713594307

even_table_node 4 7 6081 0x3317292412bab4de

end NavierStokes.Nonuniqueness.Ball
