/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The even table kernel at nodes `8` to `15` of panel `15`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 15 8 6081 0x89966195056aa97b

even_table_node 15 9 6081 0xf051e43a7004c975

even_table_node 15 10 6081 0x54116494ca90dae4

even_table_node 15 11 6081 0xe08114a15f9425d5

even_table_node 15 12 6081 0x74aa7a1c1c62f8d5

even_table_node 15 13 6081 0x8725060cec5dd872

even_table_node 15 14 6081 0x756da7cdd06ee304

even_table_node 15 15 6081 0x6e8e38f43186b01d

end NavierStokes.Nonuniqueness.Ball
