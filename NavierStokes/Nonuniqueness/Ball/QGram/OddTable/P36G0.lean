/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The odd table kernel at nodes `0` to `7` of panel `36`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 36 0 10401 0x74f5a3d380364f3d

odd_table_node 36 1 10401 0x02712294256df471

odd_table_node 36 2 10401 0x6916fc7629ff938d

odd_table_node 36 3 10401 0x34a1870d1419c177

odd_table_node 36 4 10401 0xb4f1977d1842fddd

odd_table_node 36 5 10401 0x706289b029c363a7

odd_table_node 36 6 10401 0xd3b07f9182727043

odd_table_node 36 7 10401 0x427cc5f1e4b2da44

end NavierStokes.Nonuniqueness.Ball
