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
# The even table kernel at nodes `8` to `15` of panel `13`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 13 8 6081 0xd54e03c8a60a47ba

even_table_node 13 9 6081 0xb128cfff276f7387

even_table_node 13 10 6081 0xf00dab4f76f1fcc6

even_table_node 13 11 6081 0xadd8b47f260688c8

even_table_node 13 12 6081 0xf2b3543e9ed49026

even_table_node 13 13 6081 0x01aa72bd11e8dfc6

even_table_node 13 14 6081 0x5e4b3bba8f211fd7

even_table_node 13 15 6081 0x9adb99c4dabbc2d0

end NavierStokes.Nonuniqueness.Ball
