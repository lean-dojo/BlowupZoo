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
# The odd table kernel at nodes `24` to `31` of panel `24`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 24 24 10401 0xd89fa75b078cbc82

odd_table_node 24 25 10401 0x86b94f46db93b508

odd_table_node 24 26 10401 0x57e2ea3045d0e4df

odd_table_node 24 27 10401 0x685fce31f83fa466

odd_table_node 24 28 10401 0x52bb00a4af2ef783

odd_table_node 24 29 10401 0x88eef02450515570

odd_table_node 24 30 10401 0x0bf023cc7a2ee1e2

odd_table_node 24 31 10401 0x14145530b7a201e8

end NavierStokes.Nonuniqueness.Ball
