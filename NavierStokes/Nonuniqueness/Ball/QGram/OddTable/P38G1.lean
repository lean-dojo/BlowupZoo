/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The odd table kernel at nodes `8` to `15` of panel `38`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 38 8 10401 0xf8e5364d276e2eee

odd_table_node 38 9 10401 0xa4ab7eb658391347

odd_table_node 38 10 10401 0xd197abed302e5f66

odd_table_node 38 11 10401 0x6159851028442bc0

odd_table_node 38 12 10401 0x5c4ca7c84775f5d5

odd_table_node 38 13 10401 0x4d9e9129256d3af7

odd_table_node 38 14 10401 0xabfdfad1cb3d283f

odd_table_node 38 15 10401 0x3561ca2304002817

end NavierStokes.Nonuniqueness.Ball
