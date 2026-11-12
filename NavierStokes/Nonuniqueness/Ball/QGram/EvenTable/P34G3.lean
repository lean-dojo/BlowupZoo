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
# The even table kernel at nodes `24` to `31` of panel `34`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 34 24 6081 0xb3d17e5278615df2

even_table_node 34 25 6081 0xd92925612bbfb690

even_table_node 34 26 6081 0x91ef8940ffd4e08e

even_table_node 34 27 6081 0x6551cc1c15d9522d

even_table_node 34 28 6081 0x3611bceb3721c494

even_table_node 34 29 6081 0x1c5cc4438c56d527

even_table_node 34 30 6081 0xacae1a86ddb53477

even_table_node 34 31 6081 0x7615c58abae1c52c

end NavierStokes.Nonuniqueness.Ball
