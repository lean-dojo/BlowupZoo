/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The odd table kernel at nodes `8` to `15` of panel `25`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 25 8 10401 0x94d8ca1b308a114d

odd_table_node 25 9 10401 0xec8d34b484e732bc

odd_table_node 25 10 10401 0xb8a8dcdb94f20ca1

odd_table_node 25 11 10401 0x7d5291f10de784a1

odd_table_node 25 12 10401 0x4b1190c3693e113a

odd_table_node 25 13 10401 0xe7e1d4c4815ae382

odd_table_node 25 14 10401 0xdb6c3ba2feef0e1b

odd_table_node 25 15 10401 0x04bb82e95937b5d4

end NavierStokes.Nonuniqueness.Ball
