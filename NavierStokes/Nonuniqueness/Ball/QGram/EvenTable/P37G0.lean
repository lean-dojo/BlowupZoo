/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The even table kernel at nodes `0` to `15` of panel `37`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 37 0 6081 0xe82afc920d54abe4

even_table_node 37 1 6081 0xa0d1b2e786ea1322

even_table_node 37 2 6081 0xa3b0b4b2d0ed8d3f

even_table_node 37 3 6081 0xf4b0aaa691b74244

even_table_node 37 4 6081 0x0da521e7fdaa948b

even_table_node 37 5 6081 0x51ab31e416a47e16

even_table_node 37 6 6081 0xad0fcf834fdb1f0a

even_table_node 37 7 6081 0x28859fe3648bd654

even_table_node 37 8 6081 0x1f6b33ebc830878a

even_table_node 37 9 6081 0x97d2999cc714a24b

even_table_node 37 10 6081 0xe331b3c303b355eb

even_table_node 37 11 6081 0x33b89d1b10064099

even_table_node 37 12 6081 0xe7f267ef167a2511

even_table_node 37 13 6081 0x2b4205600aa2a57c

even_table_node 37 14 6081 0x76758dc02598dc4e

even_table_node 37 15 6081 0xfc9e4f02797f997d

end NavierStokes.Nonuniqueness.Ball
