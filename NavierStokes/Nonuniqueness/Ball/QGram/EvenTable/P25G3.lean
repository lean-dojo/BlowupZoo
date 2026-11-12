/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP25

/-!
# The even table kernel at nodes `24` to `31` of panel `25`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 25 24 6081 0x5e4a380918fbb6b7

even_table_node 25 25 6081 0x3f60a84fd754d9d2

even_table_node 25 26 6081 0x6ca0e350e0c6e970

even_table_node 25 27 6081 0x5540fcaf45a70cd4

even_table_node 25 28 6081 0xb4ae8aa9b4dbad80

even_table_node 25 29 6081 0x244d5fcb51774b45

even_table_node 25 30 6081 0x4d163f01b550bdcd

even_table_node 25 31 6081 0xd8bcbaae78216209

end NavierStokes.Nonuniqueness.Ball
