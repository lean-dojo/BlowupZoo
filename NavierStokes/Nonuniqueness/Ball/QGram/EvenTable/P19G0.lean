/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The even table kernel at nodes `0` to `15` of panel `19`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 19 0 6081 0xb3c0d940ee6352eb

even_table_node 19 1 6081 0x89d9d7e79adfc004

even_table_node 19 2 6081 0xc0fd153f4bab467d

even_table_node 19 3 6081 0x2999119a3dd4bee4

even_table_node 19 4 6081 0x54c6332acbaa4aee

even_table_node 19 5 6081 0x74fb25ad1613f85b

even_table_node 19 6 6081 0x794ee88452a8ceaa

even_table_node 19 7 6081 0x442b1272e4571c0e

even_table_node 19 8 6081 0xb1df6ec52f0570bf

even_table_node 19 9 6081 0xec683b3e27aafcdc

even_table_node 19 10 6081 0x264a4bdfc1b063ba

even_table_node 19 11 6081 0xbc31edd602d93342

even_table_node 19 12 6081 0x76a61a04f4f12d4b

even_table_node 19 13 6081 0xe6497cc0c6943e3d

even_table_node 19 14 6081 0xdf39f567be8dd8f8

even_table_node 19 15 6081 0x04c175501f92ace0

end NavierStokes.Nonuniqueness.Ball
