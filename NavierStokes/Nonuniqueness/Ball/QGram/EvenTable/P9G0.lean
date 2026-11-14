/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP9

/-!
# The even table kernel at nodes `0` to `7` of panel `9`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 9 0 6081 0xfd6aa08c67df3a2e

even_table_node 9 1 6081 0xd29327c47cf75526

even_table_node 9 2 6081 0x337e52b5949ee3f3

even_table_node 9 3 6081 0xf050fac1fe1f896b

even_table_node 9 4 6081 0x81a0d4aa8fedb079

even_table_node 9 5 6081 0x185e567003627b79

even_table_node 9 6 6081 0x4c8e0525fce5ea9e

even_table_node 9 7 6081 0x738ece8777d62db4

end NavierStokes.Nonuniqueness.Ball
