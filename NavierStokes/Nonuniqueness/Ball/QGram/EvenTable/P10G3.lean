/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The even table kernel at nodes `24` to `31` of panel `10`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 10 24 6081 0x201ca302a9850783

even_table_node 10 25 6081 0xdd2adedc84ac0421

even_table_node 10 26 6081 0x0b2b8550d9d3bcfc

even_table_node 10 27 6081 0xea88487bb7943572

even_table_node 10 28 6081 0xabc0aa8738b19757

even_table_node 10 29 6081 0xcaa8578fd6d06fb1

even_table_node 10 30 6081 0x80ae52d2d8ca72b9

even_table_node 10 31 6081 0xc5f18af18479d3fb

end NavierStokes.Nonuniqueness.Ball
