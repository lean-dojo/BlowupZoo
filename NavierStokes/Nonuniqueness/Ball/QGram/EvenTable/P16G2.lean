/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The even table kernel at nodes `16` to `23` of panel `16`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 16 16 6081 0xcef6637a79406c16

even_table_node 16 17 6081 0x25ccdf99fd307e3f

even_table_node 16 18 6081 0x2e2d97ff3d34b9d0

even_table_node 16 19 6081 0x1a0e492025713d7c

even_table_node 16 20 6081 0x413fc3f117d1b5ca

even_table_node 16 21 6081 0x51450abd6417d4dc

even_table_node 16 22 6081 0xbbe01b185c9134e0

even_table_node 16 23 6081 0x5b1fc34c0eb5fc8a

end NavierStokes.Nonuniqueness.Ball
