/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23

/-!
# The even table kernel at nodes `16` to `23` of panel `23`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 23 16 6081 0x55bc74e513a125e8

even_table_node 23 17 6081 0xf4972f7d9b59fee7

even_table_node 23 18 6081 0x13b24b40a887a4f9

even_table_node 23 19 6081 0xcdb815e6b21a1d9b

even_table_node 23 20 6081 0x64306bf35f3553e2

even_table_node 23 21 6081 0x4229e09323448588

even_table_node 23 22 6081 0x2c413d1fe89f1809

even_table_node 23 23 6081 0xef4a3270c385e682

end NavierStokes.Nonuniqueness.Ball
