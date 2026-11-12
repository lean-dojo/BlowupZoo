/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The odd table kernel at nodes `24` to `31` of panel `12`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 12 24 10401 0x2c00ac7c3484c71b

odd_table_node 12 25 10401 0x55c61167296bec3b

odd_table_node 12 26 10401 0xf35039b8ae3147c6

odd_table_node 12 27 10401 0x4600734dbf4bab67

odd_table_node 12 28 10401 0x9f9d906eead6dad1

odd_table_node 12 29 10401 0x3b0abe5c40905605

odd_table_node 12 30 10401 0xc8fdf8522fa3b591

odd_table_node 12 31 10401 0xe5716b39209b51a8

end NavierStokes.Nonuniqueness.Ball
