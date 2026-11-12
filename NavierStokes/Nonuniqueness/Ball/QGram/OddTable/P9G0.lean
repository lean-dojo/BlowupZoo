/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The odd table kernel at nodes `0` to `7` of panel `9`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 9 0 10401 0x8ff9f37abb405fed

odd_table_node 9 1 10401 0x2dd3abc808e4e72c

odd_table_node 9 2 10401 0x3b79d3ac0ecc2699

odd_table_node 9 3 10401 0x99bae71f7d3f82a7

odd_table_node 9 4 10401 0x1e731627c3fe26a2

odd_table_node 9 5 10401 0xde2e7e407b5d1b77

odd_table_node 9 6 10401 0x3029e53c3c80da40

odd_table_node 9 7 10401 0x73eccf008ba80d15

end NavierStokes.Nonuniqueness.Ball
