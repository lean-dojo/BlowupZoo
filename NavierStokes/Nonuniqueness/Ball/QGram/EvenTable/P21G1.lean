/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The even table kernel at nodes `16` to `31` of panel `21`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 21 16 6081 0xb6ad96aaf9877a29

even_table_node 21 17 6081 0xf2b6ea6b8c21c694

even_table_node 21 18 6081 0x717064e4af9a8957

even_table_node 21 19 6081 0xf0775c029da97ed9

even_table_node 21 20 6081 0x23e59638cf35b207

even_table_node 21 21 6081 0xad8d703843247652

even_table_node 21 22 6081 0x443c728ea043bf42

even_table_node 21 23 6081 0x63f08b994d3d9046

even_table_node 21 24 6081 0x62e7fc5097c1ba2a

even_table_node 21 25 6081 0xd50ebac6a672b1e0

even_table_node 21 26 6081 0x5cd623e276d54fd6

even_table_node 21 27 6081 0x7dd222742a6b43b6

even_table_node 21 28 6081 0x49b28a57d9a6bb7c

even_table_node 21 29 6081 0xd3df08c423ddae3e

even_table_node 21 30 6081 0x6c49a7d524dc565f

even_table_node 21 31 6081 0x9184eff0a1547f2d

end NavierStokes.Nonuniqueness.Ball
