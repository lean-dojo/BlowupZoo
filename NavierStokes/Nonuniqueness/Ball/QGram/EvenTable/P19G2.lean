/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The even table kernel at nodes `16` to `23` of panel `19`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 19 16 6081 0x065a0c3ba19a1175

even_table_node 19 17 6081 0x2b91e791afeff04f

even_table_node 19 18 6081 0xb60b4741db587f37

even_table_node 19 19 6081 0x1eb85d05346c1c4a

even_table_node 19 20 6081 0xf6c3de9ee5299c6d

even_table_node 19 21 6081 0x6d1269e7df009e26

even_table_node 19 22 6081 0x0c113f1d6e8549d7

even_table_node 19 23 6081 0x03705d6b3079cf74

end NavierStokes.Nonuniqueness.Ball
