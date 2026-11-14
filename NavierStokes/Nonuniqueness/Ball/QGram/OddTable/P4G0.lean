/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The odd table kernel at nodes `0` to `7` of panel `4`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 4 0 10401 0xd02bd6561151f2f3

odd_table_node 4 1 10401 0x2cd1ec659c53bf54

odd_table_node 4 2 10401 0xa3709d1017ae32fb

odd_table_node 4 3 10401 0x69061b60036b0d4c

odd_table_node 4 4 10401 0xe090ee15fb5569ca

odd_table_node 4 5 10401 0x83bf5f5178a40d2a

odd_table_node 4 6 10401 0xc324879c88498bfb

odd_table_node 4 7 10401 0x66701f43b0088fef

end NavierStokes.Nonuniqueness.Ball
