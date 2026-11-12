/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The odd table kernel at nodes `8` to `15` of panel `20`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 20 8 10401 0x24efa78c70b05c12

odd_table_node 20 9 10401 0xebd4974c3fd8a0df

odd_table_node 20 10 10401 0xa56caf3c5c364381

odd_table_node 20 11 10401 0x3a2634049d6bfa4f

odd_table_node 20 12 10401 0x06a93f7f6daff92b

odd_table_node 20 13 10401 0xb83eaa4fcce76f7b

odd_table_node 20 14 10401 0xb48a0897dc750cca

odd_table_node 20 15 10401 0x720f5ce848249fb5

end NavierStokes.Nonuniqueness.Ball
