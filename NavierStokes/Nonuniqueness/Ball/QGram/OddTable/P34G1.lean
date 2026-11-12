/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The odd table kernel at nodes `8` to `15` of panel `34`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 34 8 10401 0x4f15d0f6ada40a74

odd_table_node 34 9 10401 0x5fc4e101fc64632a

odd_table_node 34 10 10401 0x2f7177266a9c6412

odd_table_node 34 11 10401 0x683dce7282f6f96b

odd_table_node 34 12 10401 0x0ea9b8aadcb09937

odd_table_node 34 13 10401 0x034101b6f5353338

odd_table_node 34 14 10401 0x0c0f7ef6d861224c

odd_table_node 34 15 10401 0x019ff6dc8f00ac48

end NavierStokes.Nonuniqueness.Ball
