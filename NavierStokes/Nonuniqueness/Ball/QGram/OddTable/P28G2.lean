/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The odd table kernel at nodes `16` to `23` of panel `28`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 28 16 10401 0xef7027364a147d0a

odd_table_node 28 17 10401 0x922a3b33d34ef3e2

odd_table_node 28 18 10401 0x02d6f3da22c14cf8

odd_table_node 28 19 10401 0xe253f2e47e40999f

odd_table_node 28 20 10401 0xf5b16547ee975dfc

odd_table_node 28 21 10401 0x9a6a415fa837ea0f

odd_table_node 28 22 10401 0x554c57e197fbac1c

odd_table_node 28 23 10401 0x9bce14cb20ac977d

end NavierStokes.Nonuniqueness.Ball
