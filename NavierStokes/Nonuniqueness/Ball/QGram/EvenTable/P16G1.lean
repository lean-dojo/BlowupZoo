/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The even table kernel at nodes `8` to `15` of panel `16`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 16 8 6081 0xdc2d7651accbb0f8

even_table_node 16 9 6081 0xfa499c46fb25ffd9

even_table_node 16 10 6081 0x9db74f17dca43376

even_table_node 16 11 6081 0x9421031f7f248de7

even_table_node 16 12 6081 0xf32c62e1e861f968

even_table_node 16 13 6081 0xbd4dbf60cf478061

even_table_node 16 14 6081 0x3e6bf720a173f3cf

even_table_node 16 15 6081 0xe86c3f2fc455a654

end NavierStokes.Nonuniqueness.Ball
