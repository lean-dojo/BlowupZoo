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
# The even table kernel at nodes `8` to `15` of panel `34`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 34 8 6081 0xdd27d57389f8b85c

even_table_node 34 9 6081 0xa897b27a3de92c30

even_table_node 34 10 6081 0x041be5d600bc2ac4

even_table_node 34 11 6081 0x5dddda5c78183ed4

even_table_node 34 12 6081 0xc93e941616ffeb74

even_table_node 34 13 6081 0xf84257bcbf6b3019

even_table_node 34 14 6081 0xc9340b624c07acc5

even_table_node 34 15 6081 0x1b5567a36098e7a3

end NavierStokes.Nonuniqueness.Ball
