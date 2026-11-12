/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The odd table kernel at nodes `24` to `31` of panel `18`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 18 24 10401 0x263b1028c68125d3

odd_table_node 18 25 10401 0x6b99f16c59061f25

odd_table_node 18 26 10401 0xb841cc5129563748

odd_table_node 18 27 10401 0xe9dc4c952bf929e3

odd_table_node 18 28 10401 0xf8f2718d57d4f465

odd_table_node 18 29 10401 0xddd04b3903e2b9f1

odd_table_node 18 30 10401 0x1fb0964ba5cecc54

odd_table_node 18 31 10401 0x9dd2594946563a8b

end NavierStokes.Nonuniqueness.Ball
