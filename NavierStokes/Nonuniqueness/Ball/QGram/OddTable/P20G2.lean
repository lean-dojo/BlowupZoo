/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The odd table kernel at nodes `16` to `23` of panel `20`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 20 16 10401 0x62e6a79d82b2d330

odd_table_node 20 17 10401 0xa3c1e5c3eb681ed0

odd_table_node 20 18 10401 0x106737ad9b5bfd38

odd_table_node 20 19 10401 0x2f44df5e3daa18b5

odd_table_node 20 20 10401 0x9815d2ed59269aad

odd_table_node 20 21 10401 0x7e83350ba109d1ae

odd_table_node 20 22 10401 0x6c1e00d984ca184b

odd_table_node 20 23 10401 0x8a265084c53f0c65

end NavierStokes.Nonuniqueness.Ball
