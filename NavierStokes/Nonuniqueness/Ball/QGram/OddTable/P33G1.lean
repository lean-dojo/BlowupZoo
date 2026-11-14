/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The odd table kernel at nodes `8` to `15` of panel `33`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 33 8 10401 0x29f063a74b18b962

odd_table_node 33 9 10401 0x6e1e654545682e62

odd_table_node 33 10 10401 0xdc628b426c016b8d

odd_table_node 33 11 10401 0xd6b64141ce1ae7d6

odd_table_node 33 12 10401 0x69eb27982924128a

odd_table_node 33 13 10401 0x53ad75635d17c808

odd_table_node 33 14 10401 0x6c3ec9f087087e10

odd_table_node 33 15 10401 0x543a2ef3b96b8c83

end NavierStokes.Nonuniqueness.Ball
