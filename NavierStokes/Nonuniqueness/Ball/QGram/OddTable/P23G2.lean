/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The odd table kernel at nodes `16` to `23` of panel `23`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 23 16 10401 0x8154d524b7c045aa

odd_table_node 23 17 10401 0x5977ae14da8b661b

odd_table_node 23 18 10401 0xf52359b470ccc090

odd_table_node 23 19 10401 0xe46630fa4504a988

odd_table_node 23 20 10401 0x921992362a54ed5e

odd_table_node 23 21 10401 0x833adecf90ac02c8

odd_table_node 23 22 10401 0x3f2d4693e1f4f952

odd_table_node 23 23 10401 0x66ffb8a9cb247281

end NavierStokes.Nonuniqueness.Ball
