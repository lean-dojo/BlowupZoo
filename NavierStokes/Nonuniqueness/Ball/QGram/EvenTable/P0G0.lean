/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The even table kernel at nodes `0` to `7` of panel `0`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 0 0 6081 0x3f5d0e8ea8cf43b4

even_table_node 0 1 6081 0xbb3f3f5d3a0c5c7e

even_table_node 0 2 6081 0x735adba33ed6f254

even_table_node 0 3 6081 0x470e8cbceb9858b9

even_table_node 0 4 6081 0xd157de1fdd81f566

even_table_node 0 5 6081 0xb192fda830e11801

even_table_node 0 6 6081 0x92e2667f3d2b3622

even_table_node 0 7 6081 0x8c13381a80f84347

end NavierStokes.Nonuniqueness.Ball
