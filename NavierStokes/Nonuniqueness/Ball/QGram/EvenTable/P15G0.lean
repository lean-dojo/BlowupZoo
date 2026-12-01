/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The even table kernel at nodes `0` to `15` of panel `15`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 15 0 6081 0x89739240ee884da1

even_table_node 15 1 6081 0x4e527ba136949851

even_table_node 15 2 6081 0x9009d7550dabe702

even_table_node 15 3 6081 0x3ef7c6ed055c5969

even_table_node 15 4 6081 0x4eecc100d516a8bb

even_table_node 15 5 6081 0xa43f2d2aa587742a

even_table_node 15 6 6081 0x05bb18a532305f10

even_table_node 15 7 6081 0xbc4f3ff7b69c72b9

even_table_node 15 8 6081 0x89966195056aa97b

even_table_node 15 9 6081 0xf051e43a7004c975

even_table_node 15 10 6081 0x54116494ca90dae4

even_table_node 15 11 6081 0xe08114a15f9425d5

even_table_node 15 12 6081 0x74aa7a1c1c62f8d5

even_table_node 15 13 6081 0x8725060cec5dd872

even_table_node 15 14 6081 0x756da7cdd06ee304

even_table_node 15 15 6081 0x6e8e38f43186b01d

end NavierStokes.Nonuniqueness.Ball
