/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The odd table kernel at nodes `0` to `7` of panel `27`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 27 0 10401 0x4856f3ac1150d188

odd_table_node 27 1 10401 0x77a34d9c46796dfb

odd_table_node 27 2 10401 0x69712e1f065ee8b5

odd_table_node 27 3 10401 0x6c1c5606095b54c7

odd_table_node 27 4 10401 0xe3fa6829735e4289

odd_table_node 27 5 10401 0x64a39e70766cb51b

odd_table_node 27 6 10401 0x5f6649d7d2ca0929

odd_table_node 27 7 10401 0x7516c25b6cd91418

end NavierStokes.Nonuniqueness.Ball
