/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21

/-!
# The odd table kernel at nodes `0` to `7` of panel `21`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 21 0 10401 0xcc799cf30355b600

odd_table_node 21 1 10401 0x42019a01c6238782

odd_table_node 21 2 10401 0x1f5a02d8bc427f3c

odd_table_node 21 3 10401 0xd0436679170567ed

odd_table_node 21 4 10401 0x7c61841c44d6d9cf

odd_table_node 21 5 10401 0x6cd4aac92f6fd1d4

odd_table_node 21 6 10401 0x6ab511cdbec1fd7a

odd_table_node 21 7 10401 0x3e56466b2e26d37b

end NavierStokes.Nonuniqueness.Ball
