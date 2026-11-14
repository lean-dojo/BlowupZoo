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
# The odd table kernel at nodes `16` to `23` of panel `10`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 10 16 10401 0x00c2db935ca58c80

odd_table_node 10 17 10401 0x019106f7803d133c

odd_table_node 10 18 10401 0x284986286fbb1296

odd_table_node 10 19 10401 0x443b482227cb2cda

odd_table_node 10 20 10401 0xec464c1b5cd08f41

odd_table_node 10 21 10401 0x7fe67b8167439ec5

odd_table_node 10 22 10401 0xd1b20ff297311f38

odd_table_node 10 23 10401 0xf5677555a7dc55cf

end NavierStokes.Nonuniqueness.Ball
