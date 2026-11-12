/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The even table kernel at nodes `0` to `7` of panel `34`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 34 0 6081 0x627ac0017ec1714b

even_table_node 34 1 6081 0x07106fc12331ff56

even_table_node 34 2 6081 0x84451a501eacd00e

even_table_node 34 3 6081 0xd6b773b914cc1119

even_table_node 34 4 6081 0xcbdf2497a0761903

even_table_node 34 5 6081 0x7b2ee4253e656ea7

even_table_node 34 6 6081 0x72bd733912b8fe79

even_table_node 34 7 6081 0x2a035a327f71191a

end NavierStokes.Nonuniqueness.Ball
