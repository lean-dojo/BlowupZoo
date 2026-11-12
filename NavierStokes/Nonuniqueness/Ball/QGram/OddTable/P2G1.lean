/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The odd table kernel at nodes `8` to `15` of panel `2`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 2 8 10401 0x499606f605a95773

odd_table_node 2 9 10401 0xecac181a9ff358c3

odd_table_node 2 10 10401 0x463df59fba2d6a34

odd_table_node 2 11 10401 0x1b58877044baee8d

odd_table_node 2 12 10401 0xe27ad35176fc7403

odd_table_node 2 13 10401 0xcff7e9ae25ebe27d

odd_table_node 2 14 10401 0x0817677e23a45d76

odd_table_node 2 15 10401 0xf0ce79f1fad9dd33

end NavierStokes.Nonuniqueness.Ball
