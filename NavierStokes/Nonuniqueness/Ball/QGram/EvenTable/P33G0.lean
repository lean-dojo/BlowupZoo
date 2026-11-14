/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The even table kernel at nodes `0` to `7` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 0 6081 0x026d2f60573768c2

even_table_node 33 1 6081 0x028c428e5ba96d0f

even_table_node 33 2 6081 0x351fbe334649365b

even_table_node 33 3 6081 0x17a0505ede1b39de

even_table_node 33 4 6081 0xb4984efcea26c931

even_table_node 33 5 6081 0x323143c1a5fd9723

even_table_node 33 6 6081 0x17d29bc7d9282df7

even_table_node 33 7 6081 0xb5037dd27fada32d

end NavierStokes.Nonuniqueness.Ball
