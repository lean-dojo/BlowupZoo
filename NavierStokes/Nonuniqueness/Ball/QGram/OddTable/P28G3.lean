/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The odd table kernel at nodes `24` to `31` of panel `28`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 28 24 10401 0x312a6d351d57681e

odd_table_node 28 25 10401 0x6d9a0b2d5280acee

odd_table_node 28 26 10401 0xa6b2f37a77d7958b

odd_table_node 28 27 10401 0x97c331057e878932

odd_table_node 28 28 10401 0xc6defe751334f586

odd_table_node 28 29 10401 0xd66a6785558925ad

odd_table_node 28 30 10401 0x71719b68e5408e29

odd_table_node 28 31 10401 0x5c27e7bf7c27b2d8

end NavierStokes.Nonuniqueness.Ball
