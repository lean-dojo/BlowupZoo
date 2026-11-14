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
# The odd table kernel at nodes `0` to `7` of panel `8`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 8 0 10401 0x9d49e7ac9661013f

odd_table_node 8 1 10401 0x0498b7a14796652f

odd_table_node 8 2 10401 0xed233831dbe00676

odd_table_node 8 3 10401 0x8e36de3e2e3cab73

odd_table_node 8 4 10401 0xb8ce18bedfd354dd

odd_table_node 8 5 10401 0xe50483b968d1dd56

odd_table_node 8 6 10401 0x3bffdfab88ee8d01

odd_table_node 8 7 10401 0xf7fc5c67c6747ed8

end NavierStokes.Nonuniqueness.Ball
