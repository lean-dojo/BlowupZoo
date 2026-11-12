/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The even table kernel at nodes `16` to `23` of panel `37`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 37 16 6081 0x4d04114aa0d5ed47

even_table_node 37 17 6081 0xb4b61f9d296f3a5e

even_table_node 37 18 6081 0xd4054c69b8fae818

even_table_node 37 19 6081 0x1ad4b864347fec38

even_table_node 37 20 6081 0x04cedbc04c4d8611

even_table_node 37 21 6081 0xa0898eca1fac194a

even_table_node 37 22 6081 0x6840611fd34e0aa2

even_table_node 37 23 6081 0x4334a25f8c84d4b8

end NavierStokes.Nonuniqueness.Ball
