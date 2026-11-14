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
# The even table kernel at nodes `0` to `7` of panel `25`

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

end NavierStokes.Nonuniqueness.Ball
