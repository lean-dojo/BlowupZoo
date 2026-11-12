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
# The odd table kernel at nodes `16` to `23` of panel `11`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 11 16 10401 0x68352c74bfdcef08

odd_table_node 11 17 10401 0x29d2cf4878d2f04d

odd_table_node 11 18 10401 0xf5d08ff2459edc4f

odd_table_node 11 19 10401 0x3c638515a857e25b

odd_table_node 11 20 10401 0x2a4d3fc0295aeb37

odd_table_node 11 21 10401 0x69024dd34faf9e86

odd_table_node 11 22 10401 0xa644396bc518fc5a

odd_table_node 11 23 10401 0xa762f583ce647598

end NavierStokes.Nonuniqueness.Ball
