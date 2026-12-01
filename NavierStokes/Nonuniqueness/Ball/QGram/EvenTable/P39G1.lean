/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The even table kernel at nodes `16` to `31` of panel `39`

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

even_table_node 39 24 6081 0xdd7930205a8fb8d1

even_table_node 39 25 6081 0xe14266ca7956fcf7

even_table_node 39 26 6081 0x4b0b089fc127697a

even_table_node 39 27 6081 0xd304ee27a5d9f951

even_table_node 39 28 6081 0x5e26120b8d85f438

even_table_node 39 29 6081 0xd8e4c2735801a185

even_table_node 39 30 6081 0x73b3667216326623

even_table_node 39 31 6081 0x72dd5a4ed487e2d3

end NavierStokes.Nonuniqueness.Ball
