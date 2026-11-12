/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The even table kernel at nodes `16` to `23` of panel `8`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 8 16 6081 0xb12b8dea808dfb26

even_table_node 8 17 6081 0x1c0b1ba52ec95e04

even_table_node 8 18 6081 0xa5040c5f8350c084

even_table_node 8 19 6081 0xfdceb3e2e10e9f26

even_table_node 8 20 6081 0xb34491e29b67393e

even_table_node 8 21 6081 0x9956073b4f3cb41a

even_table_node 8 22 6081 0x8ef94bae18d769fd

even_table_node 8 23 6081 0xdd1cd29d8ee6d9b7

end NavierStokes.Nonuniqueness.Ball
