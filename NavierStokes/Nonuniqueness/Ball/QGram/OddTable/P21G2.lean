/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The odd table kernel at nodes `16` to `23` of panel `21`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 21 16 10401 0x1b3f72465e5cbfcc

odd_table_node 21 17 10401 0x83ac56af592cd135

odd_table_node 21 18 10401 0x4ca604e5b8d289ab

odd_table_node 21 19 10401 0x305963ea80da3977

odd_table_node 21 20 10401 0x4718c418e9116d86

odd_table_node 21 21 10401 0x39a7335b96b69eae

odd_table_node 21 22 10401 0xaa783ed23c6a4003

odd_table_node 21 23 10401 0x43024ebdf4fdb513

end NavierStokes.Nonuniqueness.Ball
