/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The even table kernel at nodes `0` to `7` of panel `10`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 10 0 6081 0xac39e867477c25f3

even_table_node 10 1 6081 0x106020682a6295e5

even_table_node 10 2 6081 0xdf39303067b32090

even_table_node 10 3 6081 0xba00cb7dbcdd8425

even_table_node 10 4 6081 0xeb2634874255a94f

even_table_node 10 5 6081 0xb011db144d8052f5

even_table_node 10 6 6081 0x16254f133839adff

even_table_node 10 7 6081 0x54c7af60f8a360ec

end NavierStokes.Nonuniqueness.Ball
