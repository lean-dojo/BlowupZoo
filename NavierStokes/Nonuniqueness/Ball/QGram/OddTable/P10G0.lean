/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The odd table kernel at nodes `0` to `7` of panel `10`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 10 0 10401 0xa1c40114695cfafa

odd_table_node 10 1 10401 0xe9fc376e69e5dd54

odd_table_node 10 2 10401 0x95837a790789b8c0

odd_table_node 10 3 10401 0x21c2a5d1573bb69b

odd_table_node 10 4 10401 0xc1955724a8ed18cf

odd_table_node 10 5 10401 0x239f722fa304e47d

odd_table_node 10 6 10401 0xcfdeefce939d9d1e

odd_table_node 10 7 10401 0x7af6c0f7e42b6de1

end NavierStokes.Nonuniqueness.Ball
