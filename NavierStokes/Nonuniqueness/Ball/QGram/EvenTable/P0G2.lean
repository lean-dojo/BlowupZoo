/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP0

/-!
# The even table kernel at nodes `16` to `23` of panel `0`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 0 16 6081 0xb3c69721dfc3cc28

even_table_node 0 17 6081 0x6f3a0a8150451ed5

even_table_node 0 18 6081 0xf3a9008144e112f5

even_table_node 0 19 6081 0x33e23395f3163aab

even_table_node 0 20 6081 0x247a723f3e186e35

even_table_node 0 21 6081 0x5883f224580a3594

even_table_node 0 22 6081 0xda746ec6ffb7ea47

even_table_node 0 23 6081 0x4c64cf519cd5f9cb

end NavierStokes.Nonuniqueness.Ball
