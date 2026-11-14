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
# The even table kernel at nodes `0` to `7` of panel `13`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 13 0 6081 0xa1314d98976e7bea

even_table_node 13 1 6081 0x674056de12afb586

even_table_node 13 2 6081 0xeb64db55b523be33

even_table_node 13 3 6081 0x08e8f01a64a96246

even_table_node 13 4 6081 0x861e704d618988b7

even_table_node 13 5 6081 0x9e0dba9b6d6f1521

even_table_node 13 6 6081 0xe6c77020ae0e38ed

even_table_node 13 7 6081 0xf2e0896b3486e915

end NavierStokes.Nonuniqueness.Ball
