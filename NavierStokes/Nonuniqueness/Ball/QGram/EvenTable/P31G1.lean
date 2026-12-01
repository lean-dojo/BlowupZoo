/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP31

/-!
# The even table kernel at nodes `16` to `31` of panel `31`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 31 16 6081 0x0fcf85211930409d

even_table_node 31 17 6081 0x0b4033d2684e431e

even_table_node 31 18 6081 0x9495eb39060fc2da

even_table_node 31 19 6081 0x4b8a15e955ac8bbe

even_table_node 31 20 6081 0x9739f0467040256c

even_table_node 31 21 6081 0xa7e12b88fa9bb55b

even_table_node 31 22 6081 0x4195de4140d9474e

even_table_node 31 23 6081 0x8d7635432142fca1

even_table_node 31 24 6081 0xc9b7437f46828ba5

even_table_node 31 25 6081 0x233c637c45738c14

even_table_node 31 26 6081 0xf12eafa487ca3a03

even_table_node 31 27 6081 0xbc221e48855b594b

even_table_node 31 28 6081 0xc5649b27065ef9dd

even_table_node 31 29 6081 0x34842602132b67ff

even_table_node 31 30 6081 0x52b034a66fc0174f

even_table_node 31 31 6081 0x6d6b2ca9b8c82984

end NavierStokes.Nonuniqueness.Ball
