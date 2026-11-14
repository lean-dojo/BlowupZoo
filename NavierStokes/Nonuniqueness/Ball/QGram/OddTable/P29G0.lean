/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The odd table kernel at nodes `0` to `7` of panel `29`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 29 0 10401 0x53a985901d4d1851

odd_table_node 29 1 10401 0x0e91242bff68dfd2

odd_table_node 29 2 10401 0x7708819315062dd9

odd_table_node 29 3 10401 0x27bace1aa500c374

odd_table_node 29 4 10401 0x3915515eb0c087a1

odd_table_node 29 5 10401 0x1e9f494ed881b5e2

odd_table_node 29 6 10401 0x64b4aed5d9b5d2c6

odd_table_node 29 7 10401 0x7852e4e532d67d7e

end NavierStokes.Nonuniqueness.Ball
