/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP11

/-!
# The even table kernel at nodes `16` to `23` of panel `11`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 11 16 6081 0x3b02fb5b74f2c61e

even_table_node 11 17 6081 0x53cd9716de9e7f50

even_table_node 11 18 6081 0x1f488f58cbecd330

even_table_node 11 19 6081 0xae03c23295e8780f

even_table_node 11 20 6081 0x8b60f4cae9ded45c

even_table_node 11 21 6081 0x8ac1df2a9084778e

even_table_node 11 22 6081 0xb644611b288fbb67

even_table_node 11 23 6081 0xe024b0286e9eb04f

end NavierStokes.Nonuniqueness.Ball
