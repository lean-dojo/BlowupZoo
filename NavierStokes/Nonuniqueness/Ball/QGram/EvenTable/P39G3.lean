/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The even table kernel at nodes `24` to `31` of panel `39`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 39 24 6081 0xdd7930205a8fb8d1

even_table_node 39 25 6081 0xe14266ca7956fcf7

even_table_node 39 26 6081 0x4b0b089fc127697a

even_table_node 39 27 6081 0xd304ee27a5d9f951

even_table_node 39 28 6081 0x5e26120b8d85f438

even_table_node 39 29 6081 0xd8e4c2735801a185

even_table_node 39 30 6081 0x73b3667216326623

even_table_node 39 31 6081 0x72dd5a4ed487e2d3

end NavierStokes.Nonuniqueness.Ball
