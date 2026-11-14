/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The odd table kernel at nodes `0` to `7` of panel `34`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 34 0 10401 0x6d0cc022f67affc0

odd_table_node 34 1 10401 0x763645266734d67e

odd_table_node 34 2 10401 0xae48a64970b5dc6f

odd_table_node 34 3 10401 0xeb6dba0553a7c55e

odd_table_node 34 4 10401 0xf66b85543fba6902

odd_table_node 34 5 10401 0xc69a6d5401928712

odd_table_node 34 6 10401 0xc3549de984e5b5d9

odd_table_node 34 7 10401 0x1a32f73c7323aa73

end NavierStokes.Nonuniqueness.Ball
