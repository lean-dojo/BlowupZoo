/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The odd table kernel at nodes `16` to `23` of panel `38`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 38 16 10401 0x1aa8a962d23d69e2

odd_table_node 38 17 10401 0x0a9ab8ffddda7e18

odd_table_node 38 18 10401 0xf97ba0556e22a936

odd_table_node 38 19 10401 0x8de007c757afefd3

odd_table_node 38 20 10401 0xfc4bd2bd8250ec31

odd_table_node 38 21 10401 0x459c4d5503bda934

odd_table_node 38 22 10401 0x030c94d165ddf042

odd_table_node 38 23 10401 0x24300b8c8f6a5298

end NavierStokes.Nonuniqueness.Ball
