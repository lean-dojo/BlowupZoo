/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The odd table kernel at nodes `8` to `15` of panel `10`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 10 8 10401 0xbc729ec60bd665d7

odd_table_node 10 9 10401 0xd536d42cdcbf8b3c

odd_table_node 10 10 10401 0xa8d1a4a1426f0361

odd_table_node 10 11 10401 0x7f5f3b00d6ac3cc3

odd_table_node 10 12 10401 0x8c52a3cb145fd612

odd_table_node 10 13 10401 0xba77552bba6030ef

odd_table_node 10 14 10401 0x208b35d603d163b0

odd_table_node 10 15 10401 0x1bc43a882691ba1c

end NavierStokes.Nonuniqueness.Ball
