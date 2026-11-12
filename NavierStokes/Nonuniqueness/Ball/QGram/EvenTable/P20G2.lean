/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The even table kernel at nodes `16` to `23` of panel `20`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 20 16 6081 0xb8735caa02882170

even_table_node 20 17 6081 0xb519d1f3616a088f

even_table_node 20 18 6081 0xb3236290224b9737

even_table_node 20 19 6081 0xab7a5405ce1458e5

even_table_node 20 20 6081 0x14f0e9801ae4ac6b

even_table_node 20 21 6081 0x5596ff0abfb6c5f9

even_table_node 20 22 6081 0x5145e0116a002652

even_table_node 20 23 6081 0xa85c01f235d0d48e

end NavierStokes.Nonuniqueness.Ball
