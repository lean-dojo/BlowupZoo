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
# The odd table kernel at nodes `16` to `23` of panel `30`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 30 16 10401 0xba686216617cd5f2

odd_table_node 30 17 10401 0x43b4d6429912451b

odd_table_node 30 18 10401 0xe2e3d07233978d4e

odd_table_node 30 19 10401 0x88175bc5770a4c15

odd_table_node 30 20 10401 0x19f487c19d4ea1ba

odd_table_node 30 21 10401 0x85157cc6347b2319

odd_table_node 30 22 10401 0x2a007dc457e3c3f1

odd_table_node 30 23 10401 0xac921adb611d02bb

end NavierStokes.Nonuniqueness.Ball
