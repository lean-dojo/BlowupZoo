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
# The even table kernel at nodes `16` to `23` of panel `38`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 38 16 6081 0x911aad18c6fa84a1

even_table_node 38 17 6081 0xa59a89808a280b47

even_table_node 38 18 6081 0x3a3da5d426c021aa

even_table_node 38 19 6081 0x1e9da9878371117f

even_table_node 38 20 6081 0x4b59091a956a246c

even_table_node 38 21 6081 0x2fc723c844509362

even_table_node 38 22 6081 0xc83d6070bfb2b297

even_table_node 38 23 6081 0xf2fca1f5db638cdc

end NavierStokes.Nonuniqueness.Ball
