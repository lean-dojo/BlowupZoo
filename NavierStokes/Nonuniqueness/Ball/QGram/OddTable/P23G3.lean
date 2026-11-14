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
# The odd table kernel at nodes `24` to `31` of panel `23`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 23 24 10401 0xb22e83d01eec2b6d

odd_table_node 23 25 10401 0x79aff489063b23f7

odd_table_node 23 26 10401 0xf92090aae022b4af

odd_table_node 23 27 10401 0x7a737a4ede5424ec

odd_table_node 23 28 10401 0x376706c1c5686879

odd_table_node 23 29 10401 0xa4d516f234c5e2c1

odd_table_node 23 30 10401 0xe751f8a0b34da428

odd_table_node 23 31 10401 0xd7747d643a53e65d

end NavierStokes.Nonuniqueness.Ball
