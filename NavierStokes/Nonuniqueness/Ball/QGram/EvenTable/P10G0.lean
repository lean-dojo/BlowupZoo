/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP10

/-!
# The even table kernel at nodes `0` to `15` of panel `10`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 10 0 6081 0xac39e867477c25f3

even_table_node 10 1 6081 0x106020682a6295e5

even_table_node 10 2 6081 0xdf39303067b32090

even_table_node 10 3 6081 0xba00cb7dbcdd8425

even_table_node 10 4 6081 0xeb2634874255a94f

even_table_node 10 5 6081 0xb011db144d8052f5

even_table_node 10 6 6081 0x16254f133839adff

even_table_node 10 7 6081 0x54c7af60f8a360ec

even_table_node 10 8 6081 0xc3d0b678121b6981

even_table_node 10 9 6081 0x8442069eb7f9a7b9

even_table_node 10 10 6081 0xb3e098136b067291

even_table_node 10 11 6081 0x2d35795849fa932c

even_table_node 10 12 6081 0x2e11ba002ae89b53

even_table_node 10 13 6081 0x950b35cf5c1ec701

even_table_node 10 14 6081 0x0cf4a7ab36ab6236

even_table_node 10 15 6081 0x81d295409f7769b0

end NavierStokes.Nonuniqueness.Ball
