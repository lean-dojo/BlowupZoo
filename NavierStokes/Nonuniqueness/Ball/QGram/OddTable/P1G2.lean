/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The odd table kernel at nodes `16` to `23` of panel `1`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 1 16 10401 0x5359d1ef2d28a46d

odd_table_node 1 17 10401 0x700f092eec41925f

odd_table_node 1 18 10401 0xb9200a30361c3234

odd_table_node 1 19 10401 0x240174b24803be9f

odd_table_node 1 20 10401 0x272511843d6dfe5d

odd_table_node 1 21 10401 0x1ec276265acaadb7

odd_table_node 1 22 10401 0x26a26282a500265f

odd_table_node 1 23 10401 0x346ff37e381807aa

end NavierStokes.Nonuniqueness.Ball
