/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The odd table kernel at nodes `16` to `23` of panel `5`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 5 16 10401 0x8d68adda44b11969

odd_table_node 5 17 10401 0x6648d605539b68ee

odd_table_node 5 18 10401 0xad078d6846338680

odd_table_node 5 19 10401 0x2a310bae95674502

odd_table_node 5 20 10401 0xd3b20b76ea46ae0c

odd_table_node 5 21 10401 0xbcf1b953613a4aad

odd_table_node 5 22 10401 0xd8e749c75bde4456

odd_table_node 5 23 10401 0xb378822ef0f13d51

end NavierStokes.Nonuniqueness.Ball
