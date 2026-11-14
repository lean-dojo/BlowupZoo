/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The odd table kernel at nodes `8` to `15` of panel `19`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 19 8 10401 0x7f03d2cf7bb09296

odd_table_node 19 9 10401 0xe8019f5bbaded0e0

odd_table_node 19 10 10401 0xae31fd2858b05d42

odd_table_node 19 11 10401 0x19396e8958b1fbd8

odd_table_node 19 12 10401 0xdb01c66c27f095b9

odd_table_node 19 13 10401 0xe1f15fed6c271567

odd_table_node 19 14 10401 0x6f161bc33a074c08

odd_table_node 19 15 10401 0x01845cbb7c8550bc

end NavierStokes.Nonuniqueness.Ball
