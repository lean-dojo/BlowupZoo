/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The odd table kernel at nodes `16` to `23` of panel `39`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 39 16 10401 0xc3b2e61e28ff6abd

odd_table_node 39 17 10401 0x2b62dd8dc50f3ee7

odd_table_node 39 18 10401 0x40265a2bf75ae626

odd_table_node 39 19 10401 0x78d839d4a1dd0511

odd_table_node 39 20 10401 0xa7aa111e30426279

odd_table_node 39 21 10401 0x6f6de1d4a84c6266

odd_table_node 39 22 10401 0x65e0ba324f59fe69

odd_table_node 39 23 10401 0xabe44d9e9b051ae3

end NavierStokes.Nonuniqueness.Ball
