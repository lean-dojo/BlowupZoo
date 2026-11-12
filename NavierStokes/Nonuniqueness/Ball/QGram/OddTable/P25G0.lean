/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The odd table kernel at nodes `0` to `7` of panel `25`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 25 0 10401 0x85ef65bad785020c

odd_table_node 25 1 10401 0x567a0d8d6ce581b2

odd_table_node 25 2 10401 0x0fa92a1da4c0a633

odd_table_node 25 3 10401 0x9314307e8bb1542b

odd_table_node 25 4 10401 0x67c02b1562c81c4c

odd_table_node 25 5 10401 0x05aa87b3d731a9f7

odd_table_node 25 6 10401 0x391e6bca0fb1d47a

odd_table_node 25 7 10401 0x16fe7653b3cfa1f2

end NavierStokes.Nonuniqueness.Ball
