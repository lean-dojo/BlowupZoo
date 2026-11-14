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
# The even table kernel at nodes `8` to `15` of panel `25`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 25 8 6081 0xaaf14f450e5a715d

even_table_node 25 9 6081 0x5768eb49cd7920cf

even_table_node 25 10 6081 0x65bc9b2302c15bc3

even_table_node 25 11 6081 0x93196e3e131b0508

even_table_node 25 12 6081 0x25e8b2731b9e95ca

even_table_node 25 13 6081 0x0e8392290dae95a8

even_table_node 25 14 6081 0x1de7f63d58a660c0

even_table_node 25 15 6081 0x0b0c839a71d18889

end NavierStokes.Nonuniqueness.Ball
