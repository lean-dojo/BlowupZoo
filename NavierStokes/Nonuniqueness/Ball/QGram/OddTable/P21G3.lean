/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The odd table kernel at nodes `24` to `31` of panel `21`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 21 24 10401 0xc7c339441fc696c8

odd_table_node 21 25 10401 0x2062355c476b6357

odd_table_node 21 26 10401 0xad3a147e16ea912f

odd_table_node 21 27 10401 0x2395f1dadab8066b

odd_table_node 21 28 10401 0xfd1c3cb291e04e85

odd_table_node 21 29 10401 0x6ee13851d7f2144f

odd_table_node 21 30 10401 0xcdee08d585f6ab72

odd_table_node 21 31 10401 0x536ac507ecb3ec1a

end NavierStokes.Nonuniqueness.Ball
