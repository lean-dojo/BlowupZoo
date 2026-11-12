/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The even table kernel at nodes `0` to `7` of panel `18`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 18 0 6081 0xa615f8b4df6eb156

even_table_node 18 1 6081 0x5b454b54d2157af1

even_table_node 18 2 6081 0xf9014757300978eb

even_table_node 18 3 6081 0xb93d946e7233b767

even_table_node 18 4 6081 0x2b2a457fd65b3ff4

even_table_node 18 5 6081 0x025f792df33fbde1

even_table_node 18 6 6081 0x9a7204e4b368bb1e

even_table_node 18 7 6081 0xd9fa9ad942252e25

end NavierStokes.Nonuniqueness.Ball
