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
# The even table kernel at nodes `24` to `31` of panel `0`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 0 24 6081 0x6a5820a407756758

even_table_node 0 25 6081 0xc359d762a8ad9c2a

even_table_node 0 26 6081 0x573cc593c7fc6601

even_table_node 0 27 6081 0x150cc89ed6fa8feb

even_table_node 0 28 6081 0x7dba7dffd2de26a6

even_table_node 0 29 6081 0x0c6447179b15bd54

even_table_node 0 30 6081 0xad40d49cc0bcb714

even_table_node 0 31 6081 0x3da679833437b1c9

end NavierStokes.Nonuniqueness.Ball
