/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The odd table kernel at nodes `24` to `31` of panel `19`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 19 24 10401 0xc886d9805a45af19

odd_table_node 19 25 10401 0x4ab6458fb9878e1c

odd_table_node 19 26 10401 0xc732921832d97b0b

odd_table_node 19 27 10401 0x5e196d8c7aeb5759

odd_table_node 19 28 10401 0xe24f9fb2f12b3171

odd_table_node 19 29 10401 0x40077c7add32fabe

odd_table_node 19 30 10401 0x4ac9db1fd9f49a29

odd_table_node 19 31 10401 0x03def55e77bddf81

end NavierStokes.Nonuniqueness.Ball
