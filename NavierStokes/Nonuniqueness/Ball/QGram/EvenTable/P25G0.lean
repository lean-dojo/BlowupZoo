/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25

/-!
# The even table kernel at nodes `0` to `15` of panel `25`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 25 0 6081 0x877d97bffba8b61c

even_table_node 25 1 6081 0x72f0965532d1d616

even_table_node 25 2 6081 0x240839a83f472c1b

even_table_node 25 3 6081 0x89321604f42c26ab

even_table_node 25 4 6081 0x467bc97190eef2e2

even_table_node 25 5 6081 0x191ec6cc50295799

even_table_node 25 6 6081 0x5d1eb4d4444374ec

even_table_node 25 7 6081 0x721989021a962e42

even_table_node 25 8 6081 0xaaf14f450e5a715d

even_table_node 25 9 6081 0x5768eb49cd7920cf

even_table_node 25 10 6081 0x65bc9b2302c15bc3

even_table_node 25 11 6081 0x93196e3e131b0508

even_table_node 25 12 6081 0x25e8b2731b9e95ca

even_table_node 25 13 6081 0x0e8392290dae95a8

even_table_node 25 14 6081 0x1de7f63d58a660c0

even_table_node 25 15 6081 0x0b0c839a71d18889

end NavierStokes.Nonuniqueness.Ball
