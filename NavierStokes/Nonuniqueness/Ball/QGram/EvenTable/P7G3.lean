/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP7

/-!
# The even table kernel at nodes `24` to `31` of panel `7`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 7 24 6081 0x961ef8b0cfdb53db

even_table_node 7 25 6081 0x5caf9378d61ecec6

even_table_node 7 26 6081 0x8ea485e6ff62ea1d

even_table_node 7 27 6081 0x3f5257013ddbf016

even_table_node 7 28 6081 0x170946e87c8b59d1

even_table_node 7 29 6081 0xb9883bc7e87143bf

even_table_node 7 30 6081 0xcfad0afacc510b83

even_table_node 7 31 6081 0x98115824c3127e93

end NavierStokes.Nonuniqueness.Ball
