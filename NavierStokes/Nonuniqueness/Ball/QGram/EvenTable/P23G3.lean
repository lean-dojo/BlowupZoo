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
# The even table kernel at nodes `24` to `31` of panel `23`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 23 24 6081 0x00680fda0fa08d17

even_table_node 23 25 6081 0xe77c810a6ef813f2

even_table_node 23 26 6081 0x19ab8b3be879fcf7

even_table_node 23 27 6081 0x5f9dcb43d3b1b91e

even_table_node 23 28 6081 0x395a93c501e4226b

even_table_node 23 29 6081 0x584d54f6c6175ebb

even_table_node 23 30 6081 0xd2a0600356c8c242

even_table_node 23 31 6081 0x0763a1d2c6b0f5ae

end NavierStokes.Nonuniqueness.Ball
