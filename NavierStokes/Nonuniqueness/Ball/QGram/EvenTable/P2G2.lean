/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The even table kernel at nodes `16` to `23` of panel `2`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 2 16 6081 0x7d8fba784e503454

even_table_node 2 17 6081 0x7a3471c478d32bb8

even_table_node 2 18 6081 0x693b7d874f2883f6

even_table_node 2 19 6081 0x152b904594ae8a44

even_table_node 2 20 6081 0x333b9cf1e27e619e

even_table_node 2 21 6081 0x59b8d6adff97b6f7

even_table_node 2 22 6081 0x8015e23b053d8c93

even_table_node 2 23 6081 0x098526d2e73477e9

end NavierStokes.Nonuniqueness.Ball
