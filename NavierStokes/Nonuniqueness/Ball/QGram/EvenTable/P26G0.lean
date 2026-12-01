/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP26

/-!
# The even table kernel at nodes `0` to `15` of panel `26`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 26 0 6081 0x2e37db15e119c960

even_table_node 26 1 6081 0x1361631e11c47e41

even_table_node 26 2 6081 0xfd21dde04a1271ef

even_table_node 26 3 6081 0xd3a13b3371459e5c

even_table_node 26 4 6081 0xd7d7a8a096682a5e

even_table_node 26 5 6081 0x7927edbbdc5083f2

even_table_node 26 6 6081 0x8d0ffff1c427ae5a

even_table_node 26 7 6081 0xb63eadf346252674

even_table_node 26 8 6081 0xda6c3130a4973804

even_table_node 26 9 6081 0x486289a01bfbab21

even_table_node 26 10 6081 0xf8c081c040afeae9

even_table_node 26 11 6081 0x92e609b62800d684

even_table_node 26 12 6081 0x61c88c3f0758f698

even_table_node 26 13 6081 0xd9356f35373c320a

even_table_node 26 14 6081 0x2b87b207b9835d54

even_table_node 26 15 6081 0xdaabf10fa517d68e

end NavierStokes.Nonuniqueness.Ball
