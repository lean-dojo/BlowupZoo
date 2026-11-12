/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The even table kernel at nodes `0` to `7` of panel `6`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 6 0 6081 0x43fdc10ad3d490da

even_table_node 6 1 6081 0xc5ebb6731456671b

even_table_node 6 2 6081 0xc539cabc56ff8850

even_table_node 6 3 6081 0x2a8228dd0c940e35

even_table_node 6 4 6081 0x129d1fec0efe4dc6

even_table_node 6 5 6081 0x1b8d02be8f792936

even_table_node 6 6 6081 0x9d3371fdd0123e69

even_table_node 6 7 6081 0x2d05805cd7a24e97

end NavierStokes.Nonuniqueness.Ball
