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
# The even table kernel at nodes `8` to `15` of panel `19`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 19 8 6081 0xb1df6ec52f0570bf

even_table_node 19 9 6081 0xec683b3e27aafcdc

even_table_node 19 10 6081 0x264a4bdfc1b063ba

even_table_node 19 11 6081 0xbc31edd602d93342

even_table_node 19 12 6081 0x76a61a04f4f12d4b

even_table_node 19 13 6081 0xe6497cc0c6943e3d

even_table_node 19 14 6081 0xdf39f567be8dd8f8

even_table_node 19 15 6081 0x04c175501f92ace0

end NavierStokes.Nonuniqueness.Ball
