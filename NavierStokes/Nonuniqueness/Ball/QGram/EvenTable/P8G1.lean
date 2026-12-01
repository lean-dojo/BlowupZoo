/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The even table kernel at nodes `16` to `31` of panel `8`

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

even_table_node 8 24 6081 0x60a0ad876b63d3c7

even_table_node 8 25 6081 0x95d707cfe496c8f6

even_table_node 8 26 6081 0x783d1c21f29a3fdd

even_table_node 8 27 6081 0x2425b9b51ae4cd19

even_table_node 8 28 6081 0xefb1143b4f237da8

even_table_node 8 29 6081 0x2cdd84284fcf8314

even_table_node 8 30 6081 0x03c3350198f13cba

even_table_node 8 31 6081 0x645c0b744496e567

end NavierStokes.Nonuniqueness.Ball
