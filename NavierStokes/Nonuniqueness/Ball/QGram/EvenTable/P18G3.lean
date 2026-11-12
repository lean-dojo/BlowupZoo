/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The even table kernel at nodes `24` to `31` of panel `18`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 18 24 6081 0xdbac3aeea878b410

even_table_node 18 25 6081 0x7e29e7677b1e98dc

even_table_node 18 26 6081 0xcc101f2348dac010

even_table_node 18 27 6081 0x1cbfce33d0eea319

even_table_node 18 28 6081 0x2d2881c0603c3da0

even_table_node 18 29 6081 0x76a7a585788a2c4c

even_table_node 18 30 6081 0xcbdd55b619d2cfaa

even_table_node 18 31 6081 0x700f23f259108b20

end NavierStokes.Nonuniqueness.Ball
