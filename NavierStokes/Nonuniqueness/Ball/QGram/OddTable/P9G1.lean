/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The odd table kernel at nodes `8` to `15` of panel `9`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 9 8 10401 0x3c1369da8742abef

odd_table_node 9 9 10401 0x6ad1d0b405bf443b

odd_table_node 9 10 10401 0x14346053ba42bc95

odd_table_node 9 11 10401 0x777edfde1b848109

odd_table_node 9 12 10401 0xf309e678f4e8c3ed

odd_table_node 9 13 10401 0xda8a1ebedfaefeea

odd_table_node 9 14 10401 0x96aa3bef1e1a8594

odd_table_node 9 15 10401 0x1b83e251dce4b82d

end NavierStokes.Nonuniqueness.Ball
