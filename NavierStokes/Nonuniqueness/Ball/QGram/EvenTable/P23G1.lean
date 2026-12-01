/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23

/-!
# The even table kernel at nodes `16` to `31` of panel `23`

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

even_table_node 23 24 6081 0x00680fda0fa08d17

even_table_node 23 25 6081 0xe77c810a6ef813f2

even_table_node 23 26 6081 0x19ab8b3be879fcf7

even_table_node 23 27 6081 0x5f9dcb43d3b1b91e

even_table_node 23 28 6081 0x395a93c501e4226b

even_table_node 23 29 6081 0x584d54f6c6175ebb

even_table_node 23 30 6081 0xd2a0600356c8c242

even_table_node 23 31 6081 0x0763a1d2c6b0f5ae

end NavierStokes.Nonuniqueness.Ball
