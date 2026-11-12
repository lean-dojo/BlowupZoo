/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The odd table kernel at nodes `0` to `7` of panel `12`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 12 0 10401 0xd81f23fe7c415ffb

odd_table_node 12 1 10401 0x964e41eed255e127

odd_table_node 12 2 10401 0x5d604f02bd403d53

odd_table_node 12 3 10401 0xe9daca01462a7db0

odd_table_node 12 4 10401 0x997a2e37c60a66c0

odd_table_node 12 5 10401 0xd86db045862436ae

odd_table_node 12 6 10401 0x38a8914b88533f8e

odd_table_node 12 7 10401 0x8bb5f3860b72269c

end NavierStokes.Nonuniqueness.Ball
