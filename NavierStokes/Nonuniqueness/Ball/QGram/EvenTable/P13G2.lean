/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP13

/-!
# The even table kernel at nodes `16` to `23` of panel `13`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 13 16 6081 0x122aa1b8a43f74d1

even_table_node 13 17 6081 0x71778f6027d9b192

even_table_node 13 18 6081 0x32b58a488719b37b

even_table_node 13 19 6081 0xe6c6b5258b7e5c2c

even_table_node 13 20 6081 0xb8e70be6fb75c820

even_table_node 13 21 6081 0xb07f1472212759b5

even_table_node 13 22 6081 0x95dc37201d2d21b6

even_table_node 13 23 6081 0x57ecdf8b5e457b5d

end NavierStokes.Nonuniqueness.Ball
