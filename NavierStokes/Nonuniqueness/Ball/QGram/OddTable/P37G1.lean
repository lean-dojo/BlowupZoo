/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The odd table kernel at nodes `8` to `15` of panel `37`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 37 8 10401 0x77e328bec66c16b0

odd_table_node 37 9 10401 0x0866338d3dd641aa

odd_table_node 37 10 10401 0x81bd0392da68c9b7

odd_table_node 37 11 10401 0xbb2751914aa85769

odd_table_node 37 12 10401 0x33a029d24cba6968

odd_table_node 37 13 10401 0x2dbcb3965b39dd3b

odd_table_node 37 14 10401 0x48f595b8bcba0eb0

odd_table_node 37 15 10401 0x234fe9e1e5b59eb1

end NavierStokes.Nonuniqueness.Ball
