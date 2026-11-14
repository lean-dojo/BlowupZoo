/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The odd table kernel at nodes `24` to `31` of panel `14`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 14 24 10401 0x86741f1b369b38c8

odd_table_node 14 25 10401 0x8b88f0b568fae58f

odd_table_node 14 26 10401 0x0f95f1b32caaa9b1

odd_table_node 14 27 10401 0x3db846efe6ef167d

odd_table_node 14 28 10401 0x0cdbfbbbe12653c4

odd_table_node 14 29 10401 0x77af3b8c93f7f12a

odd_table_node 14 30 10401 0xe2383d046191c1b3

odd_table_node 14 31 10401 0x263ea81eff553c8d

end NavierStokes.Nonuniqueness.Ball
