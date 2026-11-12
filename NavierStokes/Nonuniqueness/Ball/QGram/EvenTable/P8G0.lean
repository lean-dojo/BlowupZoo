/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP8

/-!
# The even table kernel at nodes `0` to `7` of panel `8`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 8 0 6081 0x332d9679ad60fe70

even_table_node 8 1 6081 0xadfdf25462ef873f

even_table_node 8 2 6081 0x33a8066e31ded4d4

even_table_node 8 3 6081 0x7a53dee31dc50ca7

even_table_node 8 4 6081 0xe2909bcba6106eee

even_table_node 8 5 6081 0xe6cb6913a00e9ef5

even_table_node 8 6 6081 0xbb7bf181e25323de

even_table_node 8 7 6081 0x8e128d861498b0bf

end NavierStokes.Nonuniqueness.Ball
