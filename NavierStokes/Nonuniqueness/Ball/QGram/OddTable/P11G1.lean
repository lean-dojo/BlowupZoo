/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The odd table kernel at nodes `8` to `15` of panel `11`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 11 8 10401 0x771f5707284a2b83

odd_table_node 11 9 10401 0x1ff652cde61f61e6

odd_table_node 11 10 10401 0x513455b7b290ce32

odd_table_node 11 11 10401 0xba00815f1c36e963

odd_table_node 11 12 10401 0x7812265a9b131742

odd_table_node 11 13 10401 0x5d63a4eec427e75c

odd_table_node 11 14 10401 0xba081679f5e7d9e9

odd_table_node 11 15 10401 0x5aeea75ffa0c3f68

end NavierStokes.Nonuniqueness.Ball
