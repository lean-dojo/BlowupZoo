/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The even table kernel at nodes `0` to `7` of panel `37`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 37 0 6081 0xe82afc920d54abe4

even_table_node 37 1 6081 0xa0d1b2e786ea1322

even_table_node 37 2 6081 0xa3b0b4b2d0ed8d3f

even_table_node 37 3 6081 0xf4b0aaa691b74244

even_table_node 37 4 6081 0x0da521e7fdaa948b

even_table_node 37 5 6081 0x51ab31e416a47e16

even_table_node 37 6 6081 0xad0fcf834fdb1f0a

even_table_node 37 7 6081 0x28859fe3648bd654

end NavierStokes.Nonuniqueness.Ball
