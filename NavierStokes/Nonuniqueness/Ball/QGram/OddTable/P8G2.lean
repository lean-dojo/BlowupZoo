/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The odd table kernel at nodes `16` to `23` of panel `8`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 8 16 10401 0x37ff8eb0d8d98ff8

odd_table_node 8 17 10401 0x2f0ca87103d53f48

odd_table_node 8 18 10401 0x6968305317ece34a

odd_table_node 8 19 10401 0xaf69be2171b97e1f

odd_table_node 8 20 10401 0xac685da6f4cbf113

odd_table_node 8 21 10401 0x22711db2e31cd129

odd_table_node 8 22 10401 0xd7d5779a19f63aef

odd_table_node 8 23 10401 0x5744e1ff2a7d7d67

end NavierStokes.Nonuniqueness.Ball
