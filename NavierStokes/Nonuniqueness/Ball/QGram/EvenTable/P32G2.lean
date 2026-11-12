/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The even table kernel at nodes `16` to `23` of panel `32`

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

end NavierStokes.Nonuniqueness.Ball
