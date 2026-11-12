/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The odd table kernel at nodes `24` to `31` of panel `26`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 26 24 10401 0x591a2eec14a99685

odd_table_node 26 25 10401 0x6e96d619cd2465fa

odd_table_node 26 26 10401 0x682c38af8d926da1

odd_table_node 26 27 10401 0x98468e0475c2f9c8

odd_table_node 26 28 10401 0x10d92221b09b1f9b

odd_table_node 26 29 10401 0xc213be223f2115f7

odd_table_node 26 30 10401 0x1318b0ef91fd40ee

odd_table_node 26 31 10401 0x7fcd277da5b20806

end NavierStokes.Nonuniqueness.Ball
