/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP32

/-!
# The even table kernel at nodes `24` to `31` of panel `32`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 32 24 6081 0x946e511a88a35081

even_table_node 32 25 6081 0x525b820fb52ffcde

even_table_node 32 26 6081 0xf9ac06766ef3b3d5

even_table_node 32 27 6081 0x0bed4ca45a53309a

even_table_node 32 28 6081 0xf66a4becac6360a8

even_table_node 32 29 6081 0xfcd6572bd34173bb

even_table_node 32 30 6081 0xebbdb739727d81fe

even_table_node 32 31 6081 0x407db190ff3faa1f

end NavierStokes.Nonuniqueness.Ball
