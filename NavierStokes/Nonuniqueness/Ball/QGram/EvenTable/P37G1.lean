/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP37

/-!
# The even table kernel at nodes `8` to `15` of panel `37`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 37 8 6081 0x1f6b33ebc830878a

even_table_node 37 9 6081 0x97d2999cc714a24b

even_table_node 37 10 6081 0xe331b3c303b355eb

even_table_node 37 11 6081 0x33b89d1b10064099

even_table_node 37 12 6081 0xe7f267ef167a2511

even_table_node 37 13 6081 0x2b4205600aa2a57c

even_table_node 37 14 6081 0x76758dc02598dc4e

even_table_node 37 15 6081 0xfc9e4f02797f997d

end NavierStokes.Nonuniqueness.Ball
