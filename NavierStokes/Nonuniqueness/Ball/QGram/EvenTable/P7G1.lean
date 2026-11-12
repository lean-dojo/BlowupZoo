/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The even table kernel at nodes `8` to `15` of panel `7`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 7 8 6081 0xb50d06e32e7a7d12

even_table_node 7 9 6081 0xec98117128291eb7

even_table_node 7 10 6081 0x440c44876280e04c

even_table_node 7 11 6081 0xb536b69f5c1a960c

even_table_node 7 12 6081 0xe2ced0eee58d0352

even_table_node 7 13 6081 0x1e15fd440e3e1e6f

even_table_node 7 14 6081 0x640c9e8e2c87da44

even_table_node 7 15 6081 0x5d03f711cca90e7d

end NavierStokes.Nonuniqueness.Ball
