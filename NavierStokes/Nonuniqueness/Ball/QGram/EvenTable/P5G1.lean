/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The even table kernel at nodes `8` to `15` of panel `5`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 5 8 6081 0x0ca2572f41d947d4

even_table_node 5 9 6081 0x7c733507404ab209

even_table_node 5 10 6081 0x383dda415aca2866

even_table_node 5 11 6081 0x73cc4030f2067193

even_table_node 5 12 6081 0x7c835c7bda81785c

even_table_node 5 13 6081 0x71f86ea48ee1df77

even_table_node 5 14 6081 0xc760a19979c7557d

even_table_node 5 15 6081 0x6e6f7fd826fd5bf9

end NavierStokes.Nonuniqueness.Ball
