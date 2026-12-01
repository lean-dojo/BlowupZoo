/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The even table kernel at nodes `16` to `31` of panel `32`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 32 16 6081 0x81d0f042bf091ea1

even_table_node 32 17 6081 0xd34e76ca27f24227

even_table_node 32 18 6081 0x37b54e61da403386

even_table_node 32 19 6081 0xa8516734a464eb65

even_table_node 32 20 6081 0x63d6d125b98bab8b

even_table_node 32 21 6081 0xccd9129b4f2e416f

even_table_node 32 22 6081 0x5e2c9ba349984361

even_table_node 32 23 6081 0x93d2b2cf23b12d6c

even_table_node 32 24 6081 0x946e511a88a35081

even_table_node 32 25 6081 0x525b820fb52ffcde

even_table_node 32 26 6081 0xf9ac06766ef3b3d5

even_table_node 32 27 6081 0x0bed4ca45a53309a

even_table_node 32 28 6081 0xf66a4becac6360a8

even_table_node 32 29 6081 0xfcd6572bd34173bb

even_table_node 32 30 6081 0xebbdb739727d81fe

even_table_node 32 31 6081 0x407db190ff3faa1f

end NavierStokes.Nonuniqueness.Ball
