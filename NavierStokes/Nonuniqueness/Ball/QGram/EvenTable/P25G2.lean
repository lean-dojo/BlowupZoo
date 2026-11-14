/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25

/-!
# The even table kernel at nodes `16` to `23` of panel `25`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 25 16 6081 0xbcbd3e6fd7846934

even_table_node 25 17 6081 0x1d78b15bd9125c5f

even_table_node 25 18 6081 0xf5f6fc37c689dbaa

even_table_node 25 19 6081 0x8da75598dec5da1c

even_table_node 25 20 6081 0x8a68be0b2048cb81

even_table_node 25 21 6081 0x2a50d93966d5011c

even_table_node 25 22 6081 0xb5178c10d6e429e0

even_table_node 25 23 6081 0x7029cdf8219c44e8

end NavierStokes.Nonuniqueness.Ball
