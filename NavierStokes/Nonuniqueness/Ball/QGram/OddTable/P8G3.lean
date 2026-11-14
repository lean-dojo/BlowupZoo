/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The odd table kernel at nodes `24` to `31` of panel `8`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 8 24 10401 0xb2c03fc6bea1fc53

odd_table_node 8 25 10401 0x1307289bdcee7148

odd_table_node 8 26 10401 0x7de81a05fb6a3f0b

odd_table_node 8 27 10401 0x873a9751efcc93cc

odd_table_node 8 28 10401 0x7eb513fcff11f9ec

odd_table_node 8 29 10401 0x43d95cccf396dc36

odd_table_node 8 30 10401 0x816e110b32dd2a75

odd_table_node 8 31 10401 0x379280a226957d13

end NavierStokes.Nonuniqueness.Ball
