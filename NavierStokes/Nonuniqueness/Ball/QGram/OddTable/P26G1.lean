/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The odd table kernel at nodes `8` to `15` of panel `26`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 26 8 10401 0x8ad5a5d71d9ef2ff

odd_table_node 26 9 10401 0x5770feffa9e4d1c4

odd_table_node 26 10 10401 0x22bc751375e636b4

odd_table_node 26 11 10401 0xa44c16bddedc32a0

odd_table_node 26 12 10401 0x7af2569a37ce39f4

odd_table_node 26 13 10401 0x737be64652d16cfc

odd_table_node 26 14 10401 0xd16a3612551abf69

odd_table_node 26 15 10401 0x5633e0bdc91039b6

end NavierStokes.Nonuniqueness.Ball
