/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14

/-!
# The odd table kernel at nodes `0` to `7` of panel `14`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 14 0 10401 0xa80a7aebe9a39fc4

odd_table_node 14 1 10401 0xb1fdaf7f6232caaa

odd_table_node 14 2 10401 0x8b44432fa51f2903

odd_table_node 14 3 10401 0xf104e5af1b6914ea

odd_table_node 14 4 10401 0xb9ff24c3153fe300

odd_table_node 14 5 10401 0xb722baf5310daf48

odd_table_node 14 6 10401 0x0e5a052a06378a50

odd_table_node 14 7 10401 0xa15f32fa9c5989df

end NavierStokes.Nonuniqueness.Ball
