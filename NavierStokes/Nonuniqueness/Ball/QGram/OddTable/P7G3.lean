/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The odd table kernel at nodes `24` to `31` of panel `7`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 7 24 10401 0x0a7a1cccb4fcca26

odd_table_node 7 25 10401 0x971c83c62985d03f

odd_table_node 7 26 10401 0x2d9e72d234a2c8f8

odd_table_node 7 27 10401 0x5ecf066ac8d15dc6

odd_table_node 7 28 10401 0x7684272be29d562c

odd_table_node 7 29 10401 0x576ed3f978c4c3fc

odd_table_node 7 30 10401 0xcabba7090274297d

odd_table_node 7 31 10401 0xdb939f798d0c2a32

end NavierStokes.Nonuniqueness.Ball
