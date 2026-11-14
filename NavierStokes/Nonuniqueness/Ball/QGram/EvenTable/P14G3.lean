/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP14

/-!
# The even table kernel at nodes `24` to `31` of panel `14`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 14 24 6081 0xa706aacb3be1b15b

even_table_node 14 25 6081 0x5da82b40d5bbed71

even_table_node 14 26 6081 0x09bb8350f46ff5c4

even_table_node 14 27 6081 0x40d246bcdfa9499a

even_table_node 14 28 6081 0x08b182ec5d4bfe16

even_table_node 14 29 6081 0x30cebee748cfc5c7

even_table_node 14 30 6081 0x673dec39d0fa60a2

even_table_node 14 31 6081 0x81877cb83712b844

end NavierStokes.Nonuniqueness.Ball
