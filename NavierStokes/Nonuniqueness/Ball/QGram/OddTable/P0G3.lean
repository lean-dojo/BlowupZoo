/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The odd table kernel at nodes `24` to `31` of panel `0`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 0 24 10401 0xc7c1af67167481f2

odd_table_node 0 25 10401 0x419ba8c7a30cd0f5

odd_table_node 0 26 10401 0xac3152c5229c34f3

odd_table_node 0 27 10401 0x2d89531370886c0e

odd_table_node 0 28 10401 0x31fe504ee22a6171

odd_table_node 0 29 10401 0x8c61eb1eb15dc860

odd_table_node 0 30 10401 0x391472fbb90308e4

odd_table_node 0 31 10401 0x89ef6b6fa0c35a2e

end NavierStokes.Nonuniqueness.Ball
