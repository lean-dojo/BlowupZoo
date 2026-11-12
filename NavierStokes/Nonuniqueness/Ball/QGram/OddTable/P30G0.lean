/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30

/-!
# The odd table kernel at nodes `0` to `7` of panel `30`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 30 0 10401 0x11565113f94e5b9a

odd_table_node 30 1 10401 0x95c039f4c7fc5c41

odd_table_node 30 2 10401 0xb14733d326082413

odd_table_node 30 3 10401 0x552bd16693a89b51

odd_table_node 30 4 10401 0x492c19d8ae8c50c8

odd_table_node 30 5 10401 0xfd87f71f78f43327

odd_table_node 30 6 10401 0x5bc3c83849fd5898

odd_table_node 30 7 10401 0x5645136d23d97420

end NavierStokes.Nonuniqueness.Ball
