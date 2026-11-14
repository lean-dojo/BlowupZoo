/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The odd table kernel at nodes `16` to `23` of panel `22`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 22 16 10401 0x5ac0b48a71274289

odd_table_node 22 17 10401 0x7a5c33dea5bb1c64

odd_table_node 22 18 10401 0x5977d7bef093aef2

odd_table_node 22 19 10401 0xe84bcc2fe4e4937a

odd_table_node 22 20 10401 0xf8b365183b71e3e9

odd_table_node 22 21 10401 0x33b48142511b5ab2

odd_table_node 22 22 10401 0xea7721bc24b1f16a

odd_table_node 22 23 10401 0x72f728e285dbc512

end NavierStokes.Nonuniqueness.Ball
