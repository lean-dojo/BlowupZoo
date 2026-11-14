/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The odd table kernel at nodes `16` to `23` of panel `6`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 6 16 10401 0xf729089bed619e37

odd_table_node 6 17 10401 0xf2c31a9c511c7049

odd_table_node 6 18 10401 0xab790fd06a6c80c6

odd_table_node 6 19 10401 0xa9117401c40cd451

odd_table_node 6 20 10401 0xf82c843812c9f11f

odd_table_node 6 21 10401 0x45841301dd1bc3dc

odd_table_node 6 22 10401 0xf926b133c22f0d23

odd_table_node 6 23 10401 0xfdd8df261d690f51

end NavierStokes.Nonuniqueness.Ball
