/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The even table kernel at nodes `0` to `7` of panel `35`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 35 0 6081 0x1a487a410d012511

even_table_node 35 1 6081 0x99ae8e8b871e3597

even_table_node 35 2 6081 0x229452e5d36b1a53

even_table_node 35 3 6081 0x8a5c9a3a5ce70ecf

even_table_node 35 4 6081 0xb8cde80e0f95355d

even_table_node 35 5 6081 0x7e3e154b9305e62e

even_table_node 35 6 6081 0x05bff5a49f42692f

even_table_node 35 7 6081 0x7e07ad829b938a9f

end NavierStokes.Nonuniqueness.Ball
