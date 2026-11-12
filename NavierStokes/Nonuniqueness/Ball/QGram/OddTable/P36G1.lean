/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The odd table kernel at nodes `8` to `15` of panel `36`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 36 8 10401 0x2d77f6c235decad8

odd_table_node 36 9 10401 0x17ef2bb8609305b8

odd_table_node 36 10 10401 0xb0125d9d86b36c10

odd_table_node 36 11 10401 0xf86c27bda8655cbb

odd_table_node 36 12 10401 0xf61d8680dbe1d37f

odd_table_node 36 13 10401 0x95349d5d84c15448

odd_table_node 36 14 10401 0x1266cd09956668ad

odd_table_node 36 15 10401 0x00e183f779a4176e

end NavierStokes.Nonuniqueness.Ball
