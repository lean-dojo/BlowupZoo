/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The even table kernel at nodes `16` to `23` of panel `39`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 39 16 6081 0x05b44601a02497c4

even_table_node 39 17 6081 0x909aba4f28bcfd60

even_table_node 39 18 6081 0x0868b641c65733f8

even_table_node 39 19 6081 0xc12d07db12f02f37

even_table_node 39 20 6081 0x7c7d70bfb4c463b5

even_table_node 39 21 6081 0xaf4339b20c93e833

even_table_node 39 22 6081 0x7c332ef3f21839f5

even_table_node 39 23 6081 0xe190eda8b1b8f4ab

end NavierStokes.Nonuniqueness.Ball
