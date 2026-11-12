/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The even table kernel at nodes `16` to `23` of panel `21`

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

end NavierStokes.Nonuniqueness.Ball
