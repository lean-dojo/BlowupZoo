/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The even table kernel at nodes `0` to `7` of panel `38`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 38 0 6081 0x5a887b569071d5d7

even_table_node 38 1 6081 0x50cb748f4a7abf62

even_table_node 38 2 6081 0xb875f62a4d944fff

even_table_node 38 3 6081 0x74f85bec7fd78cae

even_table_node 38 4 6081 0xe351866a01eadcb8

even_table_node 38 5 6081 0x7ac80447c147ff50

even_table_node 38 6 6081 0xb77b410e1d2105ce

even_table_node 38 7 6081 0xddda27fa18de37dc

end NavierStokes.Nonuniqueness.Ball
