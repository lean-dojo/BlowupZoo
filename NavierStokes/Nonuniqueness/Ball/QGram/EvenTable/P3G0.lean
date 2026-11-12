/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The even table kernel at nodes `0` to `7` of panel `3`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 3 0 6081 0xa27a5a7a6a52efd4

even_table_node 3 1 6081 0xc6f0ee1b6686914a

even_table_node 3 2 6081 0x43809b6db098c0c0

even_table_node 3 3 6081 0x895bb41843e189f7

even_table_node 3 4 6081 0xa95abfa0db76f937

even_table_node 3 5 6081 0x7abebc177f6a0b32

even_table_node 3 6 6081 0x9ae9d3f720d72443

even_table_node 3 7 6081 0x77dcacd46cf63526

end NavierStokes.Nonuniqueness.Ball
