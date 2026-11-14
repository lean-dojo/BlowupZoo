/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The even table kernel at nodes `16` to `23` of panel `14`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 14 16 6081 0x64d8879df6afa120

even_table_node 14 17 6081 0x50680620a861f2db

even_table_node 14 18 6081 0x4b257668faeb7b3b

even_table_node 14 19 6081 0x2e7ead55a73da23a

even_table_node 14 20 6081 0x85359d95e86b04b6

even_table_node 14 21 6081 0xfd9846f958694f83

even_table_node 14 22 6081 0xe54caf278fda985d

even_table_node 14 23 6081 0x917b6d4512650e1f

end NavierStokes.Nonuniqueness.Ball
