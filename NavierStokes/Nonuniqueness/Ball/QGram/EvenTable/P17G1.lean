/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP17

/-!
# The even table kernel at nodes `8` to `15` of panel `17`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 17 8 6081 0x313d1b9339afcef4

even_table_node 17 9 6081 0x2ad9806de5779771

even_table_node 17 10 6081 0xf3035ae2f4283143

even_table_node 17 11 6081 0x75b9b35739e3e7c9

even_table_node 17 12 6081 0xd853b8fe52de9823

even_table_node 17 13 6081 0xd3d3d1c8b9465b2f

even_table_node 17 14 6081 0x686b67b57293e47d

even_table_node 17 15 6081 0x2a4644fbf7ffb91d

end NavierStokes.Nonuniqueness.Ball
