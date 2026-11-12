/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24

/-!
# The odd table kernel at nodes `16` to `23` of panel `24`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 24 16 10401 0x0664e5eae86f8f75

odd_table_node 24 17 10401 0x9cf665b7fb71aa03

odd_table_node 24 18 10401 0x42f4e45f79ecad65

odd_table_node 24 19 10401 0x346d8a9717bcd738

odd_table_node 24 20 10401 0xb8fdf49a29abc70c

odd_table_node 24 21 10401 0x7dac1f4651cbad7e

odd_table_node 24 22 10401 0x38016d326ebdaeda

odd_table_node 24 23 10401 0x6e929c07de77fd5c

end NavierStokes.Nonuniqueness.Ball
