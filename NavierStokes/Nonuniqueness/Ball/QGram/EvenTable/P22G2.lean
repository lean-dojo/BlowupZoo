/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP22

/-!
# The even table kernel at nodes `16` to `23` of panel `22`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 22 16 6081 0x80e55cc51ad5218c

even_table_node 22 17 6081 0x8f48aca861cd6e9d

even_table_node 22 18 6081 0x3a3a68c9236f19cd

even_table_node 22 19 6081 0x90a925c05cb1e2ae

even_table_node 22 20 6081 0xe7d1cb181864a63c

even_table_node 22 21 6081 0xbaa008a96ef58693

even_table_node 22 22 6081 0x5d7072d994374c38

even_table_node 22 23 6081 0x489dd479317ca9d6

end NavierStokes.Nonuniqueness.Ball
