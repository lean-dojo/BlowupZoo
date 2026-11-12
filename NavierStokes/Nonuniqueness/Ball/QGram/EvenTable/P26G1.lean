/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The even table kernel at nodes `8` to `15` of panel `26`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 26 8 6081 0xda6c3130a4973804

even_table_node 26 9 6081 0x486289a01bfbab21

even_table_node 26 10 6081 0xf8c081c040afeae9

even_table_node 26 11 6081 0x92e609b62800d684

even_table_node 26 12 6081 0x61c88c3f0758f698

even_table_node 26 13 6081 0xd9356f35373c320a

even_table_node 26 14 6081 0x2b87b207b9835d54

even_table_node 26 15 6081 0xdaabf10fa517d68e

end NavierStokes.Nonuniqueness.Ball
