/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP3

/-!
# The even table kernel at nodes `24` to `31` of panel `3`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 3 24 6081 0x38b960ea4c7573c6

even_table_node 3 25 6081 0xa192f6575ddbf6b9

even_table_node 3 26 6081 0xefe4ddea201db057

even_table_node 3 27 6081 0x21f9bf7bd28720a5

even_table_node 3 28 6081 0x7aa13e713a8fd19a

even_table_node 3 29 6081 0x4ea3cbf69873b999

even_table_node 3 30 6081 0xa54049f8f154cd59

even_table_node 3 31 6081 0x8b6c9ab803266308

end NavierStokes.Nonuniqueness.Ball
