/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP30

/-!
# The odd table kernel at nodes `8` to `15` of panel `30`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 30 8 10401 0x7d6d1af9cbbaf573

odd_table_node 30 9 10401 0x03129179132beab8

odd_table_node 30 10 10401 0x83bc2e68a9b3b5d5

odd_table_node 30 11 10401 0x88e5b47d8ce8ea1c

odd_table_node 30 12 10401 0xf4413b83896811f2

odd_table_node 30 13 10401 0xc1679e53483ba39b

odd_table_node 30 14 10401 0x948f1f693c12544c

odd_table_node 30 15 10401 0x106a434f0b6ed746

end NavierStokes.Nonuniqueness.Ball
