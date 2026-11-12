/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The even table kernel at nodes `24` to `31` of panel `35`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 35 24 6081 0x0bc6379d6e9c4141

even_table_node 35 25 6081 0x560584e814fa27a1

even_table_node 35 26 6081 0xe74306feef1c8577

even_table_node 35 27 6081 0x92a2bef2ef4cfaa1

even_table_node 35 28 6081 0xcb9b9fe3a68a2ffa

even_table_node 35 29 6081 0x2df047d62aa7e5dc

even_table_node 35 30 6081 0xf16420641af76f65

even_table_node 35 31 6081 0x838ff6f2fda26c51

end NavierStokes.Nonuniqueness.Ball
