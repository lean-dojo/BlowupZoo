/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The odd table kernel at nodes `0` to `7` of panel `11`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 11 0 10401 0x3e112b76886955a0

odd_table_node 11 1 10401 0xabb1e714566aa8a0

odd_table_node 11 2 10401 0x833240c8260316fe

odd_table_node 11 3 10401 0x281a46dfcd852511

odd_table_node 11 4 10401 0x1e5a5c545d2ef512

odd_table_node 11 5 10401 0xb7b8e36917562b60

odd_table_node 11 6 10401 0x42298295018b1ec3

odd_table_node 11 7 10401 0xf93012bfb4735da4

end NavierStokes.Nonuniqueness.Ball
