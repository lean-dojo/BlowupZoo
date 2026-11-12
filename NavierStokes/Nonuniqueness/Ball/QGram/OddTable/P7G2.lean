/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The odd table kernel at nodes `16` to `23` of panel `7`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 7 16 10401 0x1a5eca50e3fa55e1

odd_table_node 7 17 10401 0x79c1ecff37af8337

odd_table_node 7 18 10401 0xbe7ac28665b7c812

odd_table_node 7 19 10401 0xed8a2120f4bad357

odd_table_node 7 20 10401 0xd9ce2b0751e8c23f

odd_table_node 7 21 10401 0x9a40b3514afe8221

odd_table_node 7 22 10401 0xb8b7280cf2401317

odd_table_node 7 23 10401 0x24e3c912dcd09089

end NavierStokes.Nonuniqueness.Ball
