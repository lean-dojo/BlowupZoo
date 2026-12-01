/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The even table kernel at nodes `16` to `31` of panel `34`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 34 16 6081 0xa44a8a30fb2d6cdc

even_table_node 34 17 6081 0x9270684deac407b6

even_table_node 34 18 6081 0x5c0435830aec2882

even_table_node 34 19 6081 0xbc26218046e451f4

even_table_node 34 20 6081 0xc6399cff47a99d4b

even_table_node 34 21 6081 0x37a96507c0e39291

even_table_node 34 22 6081 0xa1f8006b593e3d9a

even_table_node 34 23 6081 0x508bd0ef1705ff52

even_table_node 34 24 6081 0xb3d17e5278615df2

even_table_node 34 25 6081 0xd92925612bbfb690

even_table_node 34 26 6081 0x91ef8940ffd4e08e

even_table_node 34 27 6081 0x6551cc1c15d9522d

even_table_node 34 28 6081 0x3611bceb3721c494

even_table_node 34 29 6081 0x1c5cc4438c56d527

even_table_node 34 30 6081 0xacae1a86ddb53477

even_table_node 34 31 6081 0x7615c58abae1c52c

end NavierStokes.Nonuniqueness.Ball
