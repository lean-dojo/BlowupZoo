/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP2

/-!
# The even table kernel at nodes `8` to `15` of panel `2`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 2 8 6081 0xab93fedbca4c2e32

even_table_node 2 9 6081 0x8ea2ea64742b2973

even_table_node 2 10 6081 0x112ccc3155db37ea

even_table_node 2 11 6081 0x14604be8fc3305c8

even_table_node 2 12 6081 0xb454f77d7b7d6c42

even_table_node 2 13 6081 0x497ca016f9772b4e

even_table_node 2 14 6081 0xd831c3da2de9626e

even_table_node 2 15 6081 0x898f0c365ccfc103

end NavierStokes.Nonuniqueness.Ball
