/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The even table kernel at nodes `24` to `31` of panel `36`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 36 24 6081 0x3ba84fa6b46f5bb6

even_table_node 36 25 6081 0xf5f07d443cfb840d

even_table_node 36 26 6081 0x9aee3c5ab3937581

even_table_node 36 27 6081 0xd29b51e3c8fe9036

even_table_node 36 28 6081 0x5e0c6c9737ce646c

even_table_node 36 29 6081 0x6eb94944de3b8a7e

even_table_node 36 30 6081 0x6deb3c956f18f563

even_table_node 36 31 6081 0xf207fb87a0253e6c

end NavierStokes.Nonuniqueness.Ball
