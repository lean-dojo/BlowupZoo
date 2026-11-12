/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The odd table kernel at nodes `0` to `7` of panel `5`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 5 0 10401 0x5534a1ce5ce9f4b5

odd_table_node 5 1 10401 0x1be6fec983782d39

odd_table_node 5 2 10401 0x76ec11d047bef165

odd_table_node 5 3 10401 0x2aa8a3e0c060f2ad

odd_table_node 5 4 10401 0x79de025825b26689

odd_table_node 5 5 10401 0x416ee2f22d0ba4ec

odd_table_node 5 6 10401 0xbbdc3a963684f325

odd_table_node 5 7 10401 0xf056427eb78a6949

end NavierStokes.Nonuniqueness.Ball
