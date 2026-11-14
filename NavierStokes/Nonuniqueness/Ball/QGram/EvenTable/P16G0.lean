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
# The even table kernel at nodes `0` to `7` of panel `16`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 16 0 6081 0x0322ab7b7659a66b

even_table_node 16 1 6081 0x1c2ab3f9b5c4e440

even_table_node 16 2 6081 0x7b6a5d950f870c34

even_table_node 16 3 6081 0x40d487cab627c519

even_table_node 16 4 6081 0x77cde705e99a3d9d

even_table_node 16 5 6081 0xb42f2964cd27aefb

even_table_node 16 6 6081 0x848ac9452a68c655

even_table_node 16 7 6081 0xabf5088cbab7a5c9

end NavierStokes.Nonuniqueness.Ball
