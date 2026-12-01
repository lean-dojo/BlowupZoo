/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The even table kernel at nodes `16` to `31` of panel `37`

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

even_table_node 37 24 6081 0x045c1b71c4e8fd46

even_table_node 37 25 6081 0xd9f20d478b10ee45

even_table_node 37 26 6081 0xcb49ff959648c3dc

even_table_node 37 27 6081 0xa853ee47b4368669

even_table_node 37 28 6081 0x2bb6c8b6c92556cb

even_table_node 37 29 6081 0xccf8823a95c85a72

even_table_node 37 30 6081 0x1df5ba7b459558b5

even_table_node 37 31 6081 0xe0cc8f462de83a0e

end NavierStokes.Nonuniqueness.Ball
