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
# The odd table kernel at nodes `0` to `7` of panel `23`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 23 0 10401 0x63efb9274f7cfd19

odd_table_node 23 1 10401 0x9354ba32726418d3

odd_table_node 23 2 10401 0x28763444a189454d

odd_table_node 23 3 10401 0x8a4191e93ab16b1d

odd_table_node 23 4 10401 0xe19ae2dd87766989

odd_table_node 23 5 10401 0x355f9e66eed7f321

odd_table_node 23 6 10401 0xfbbd34cfc805255e

odd_table_node 23 7 10401 0x0697faadf8727358

end NavierStokes.Nonuniqueness.Ball
