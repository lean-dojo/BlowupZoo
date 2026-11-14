/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19

/-!
# The odd table kernel at nodes `16` to `23` of panel `19`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 19 16 10401 0x15cfc777125de755

odd_table_node 19 17 10401 0xbc656997b9e49b2d

odd_table_node 19 18 10401 0x1dc5cd8c39e1a68b

odd_table_node 19 19 10401 0x0515b2e1e907af79

odd_table_node 19 20 10401 0xf68102041ac498a9

odd_table_node 19 21 10401 0x255e66765cab58fc

odd_table_node 19 22 10401 0x8b8a76e2d6ede71b

odd_table_node 19 23 10401 0x115248980df78a47

end NavierStokes.Nonuniqueness.Ball
