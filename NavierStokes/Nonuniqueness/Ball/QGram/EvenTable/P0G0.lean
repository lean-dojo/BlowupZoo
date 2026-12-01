/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The even table kernel at nodes `0` to `15` of panel `0`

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

even_table_node 0 8 6081 0xb80e8836cd3c6494

even_table_node 0 9 6081 0x0dd4332ee24f8675

even_table_node 0 10 6081 0x48d8ed57e1d4151c

even_table_node 0 11 6081 0x1096fd66298882d5

even_table_node 0 12 6081 0xb70a685680cb72dd

even_table_node 0 13 6081 0x405fe98dbc924be8

even_table_node 0 14 6081 0x038563800c5ef69d

even_table_node 0 15 6081 0xf59e84f3849df8fd

end NavierStokes.Nonuniqueness.Ball
