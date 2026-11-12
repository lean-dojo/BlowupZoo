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
# The even table kernel at nodes `8` to `15` of panel `10`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 10 8 6081 0xc3d0b678121b6981

even_table_node 10 9 6081 0x8442069eb7f9a7b9

even_table_node 10 10 6081 0xb3e098136b067291

even_table_node 10 11 6081 0x2d35795849fa932c

even_table_node 10 12 6081 0x2e11ba002ae89b53

even_table_node 10 13 6081 0x950b35cf5c1ec701

even_table_node 10 14 6081 0x0cf4a7ab36ab6236

even_table_node 10 15 6081 0x81d295409f7769b0

end NavierStokes.Nonuniqueness.Ball
