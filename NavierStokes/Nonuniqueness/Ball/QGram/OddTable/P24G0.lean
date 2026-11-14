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
# The odd table kernel at nodes `0` to `7` of panel `24`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 24 0 10401 0x7c3f175d67f13a4b

odd_table_node 24 1 10401 0x0bb26db6bc5abdbe

odd_table_node 24 2 10401 0x22e6799cdbec2e46

odd_table_node 24 3 10401 0xfb8e3effff3cd001

odd_table_node 24 4 10401 0x80c79eb3a9a3fb35

odd_table_node 24 5 10401 0xb53a48c6e2dfb00a

odd_table_node 24 6 10401 0x0a43a92e55248472

odd_table_node 24 7 10401 0x0b9d07559a0b8ec8

end NavierStokes.Nonuniqueness.Ball
