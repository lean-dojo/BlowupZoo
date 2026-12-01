/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The even table kernel at nodes `0` to `15` of panel `3`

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

even_table_node 3 8 6081 0x2d93936da5fb96ab

even_table_node 3 9 6081 0x86c5ec64776f2b3c

even_table_node 3 10 6081 0xec2b9970c24a3bd1

even_table_node 3 11 6081 0x05b660eae8ba2ff2

even_table_node 3 12 6081 0x12b4a709986182ab

even_table_node 3 13 6081 0x12aad490f470802b

even_table_node 3 14 6081 0x6db27683e63d4a05

even_table_node 3 15 6081 0xb51f7c34ffed8571

end NavierStokes.Nonuniqueness.Ball
