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
# The odd table kernel at nodes `16` to `23` of panel `9`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 9 16 10401 0x3c42393ed057ad6a

odd_table_node 9 17 10401 0x7c43ec87a999db17

odd_table_node 9 18 10401 0x6ce98cd65b9c925a

odd_table_node 9 19 10401 0x534b4a173f982f06

odd_table_node 9 20 10401 0x3d58ebc581f41a27

odd_table_node 9 21 10401 0x8ff6e714e7ca97e3

odd_table_node 9 22 10401 0x7befbbd1b69fc56b

odd_table_node 9 23 10401 0x83cf3f6d32b1c926

end NavierStokes.Nonuniqueness.Ball
