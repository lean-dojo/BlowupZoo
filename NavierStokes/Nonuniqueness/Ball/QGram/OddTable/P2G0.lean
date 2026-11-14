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
# The odd table kernel at nodes `0` to `7` of panel `2`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 2 0 10401 0x377d10e9f4548513

odd_table_node 2 1 10401 0x1b1f48226414f13b

odd_table_node 2 2 10401 0x47e64ba48f8caf28

odd_table_node 2 3 10401 0xe12ac773a4be98ca

odd_table_node 2 4 10401 0x2d3fdaf6a9aa9744

odd_table_node 2 5 10401 0x6634550ace26a674

odd_table_node 2 6 10401 0x485f96f885d675f1

odd_table_node 2 7 10401 0x91ab5c2c57ada18e

end NavierStokes.Nonuniqueness.Ball
