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
# The odd table kernel at nodes `16` to `23` of panel `2`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 2 16 10401 0xa4a94f5d68da177c

odd_table_node 2 17 10401 0xa73592eb3745fd14

odd_table_node 2 18 10401 0x6d0f97479e4e1365

odd_table_node 2 19 10401 0x0384a898f9bedb98

odd_table_node 2 20 10401 0xb034755f0a484613

odd_table_node 2 21 10401 0xe912f890d0a2fd7f

odd_table_node 2 22 10401 0x581df2c64598fb83

odd_table_node 2 23 10401 0xfa2233932a9f8a7f

end NavierStokes.Nonuniqueness.Ball
