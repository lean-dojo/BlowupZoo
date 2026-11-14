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
# The odd table kernel at nodes `24` to `31` of panel `5`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 5 24 10401 0xeb22b2e13c36e329

odd_table_node 5 25 10401 0x3c04042228dedab5

odd_table_node 5 26 10401 0x2bfafe53127723cc

odd_table_node 5 27 10401 0x396e7960cadb6bd5

odd_table_node 5 28 10401 0x0177b99f1383e932

odd_table_node 5 29 10401 0x95f41e9e0f1d527d

odd_table_node 5 30 10401 0xc32ea9a9a55c224c

odd_table_node 5 31 10401 0x0fe05e79cb2b72dc

end NavierStokes.Nonuniqueness.Ball
