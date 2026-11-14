/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The odd table kernel at nodes `0` to `7` of panel `13`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 13 0 10401 0xc596f8a731d0a4b0

odd_table_node 13 1 10401 0x58171b260759d899

odd_table_node 13 2 10401 0xa27093b377edebf3

odd_table_node 13 3 10401 0xa3a274d8318acd7a

odd_table_node 13 4 10401 0x4084f1f53e9b1370

odd_table_node 13 5 10401 0xd2afd65099db61a0

odd_table_node 13 6 10401 0x7bb100f0a6318200

odd_table_node 13 7 10401 0xe8d03adc84339396

end NavierStokes.Nonuniqueness.Ball
