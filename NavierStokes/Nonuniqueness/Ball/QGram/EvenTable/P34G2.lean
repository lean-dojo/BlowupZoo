/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP34

/-!
# The even table kernel at nodes `16` to `23` of panel `34`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 34 16 6081 0xa44a8a30fb2d6cdc

even_table_node 34 17 6081 0x9270684deac407b6

even_table_node 34 18 6081 0x5c0435830aec2882

even_table_node 34 19 6081 0xbc26218046e451f4

even_table_node 34 20 6081 0xc6399cff47a99d4b

even_table_node 34 21 6081 0x37a96507c0e39291

even_table_node 34 22 6081 0xa1f8006b593e3d9a

even_table_node 34 23 6081 0x508bd0ef1705ff52

end NavierStokes.Nonuniqueness.Ball
