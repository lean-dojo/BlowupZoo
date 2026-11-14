/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The odd table kernel at nodes `0` to `7` of panel `39`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 39 0 10401 0xcf043e2411554f0f

odd_table_node 39 1 10401 0x821cc99005090dfa

odd_table_node 39 2 10401 0xfda7091bac16f9e3

odd_table_node 39 3 10401 0x74b8d1d18b493338

odd_table_node 39 4 10401 0x2583c677763c07fd

odd_table_node 39 5 10401 0x52377ac5369fd80d

odd_table_node 39 6 10401 0x97fa28d7b2e339e2

odd_table_node 39 7 10401 0xd281a563cd12b09b

end NavierStokes.Nonuniqueness.Ball
