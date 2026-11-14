/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The odd table kernel at nodes `24` to `31` of panel `20`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 20 24 10401 0x7e83e3b02497cfc5

odd_table_node 20 25 10401 0xf7db4a193c9dd8b1

odd_table_node 20 26 10401 0x4025348ff1c4f4e7

odd_table_node 20 27 10401 0x4507ba8bc355a04b

odd_table_node 20 28 10401 0xd44b4ba72546db21

odd_table_node 20 29 10401 0xc2abfe87d34f411f

odd_table_node 20 30 10401 0x3e2f9fc19e3b0af0

odd_table_node 20 31 10401 0x407243d0b60f09e4

end NavierStokes.Nonuniqueness.Ball
