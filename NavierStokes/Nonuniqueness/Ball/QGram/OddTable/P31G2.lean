/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The odd table kernel at nodes `16` to `23` of panel `31`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 31 16 10401 0xfefe51d588429014

odd_table_node 31 17 10401 0x94cee8929fd8033d

odd_table_node 31 18 10401 0xf5629154c516f64c

odd_table_node 31 19 10401 0x55c59f76821e4b8d

odd_table_node 31 20 10401 0x27c9bb20441c4105

odd_table_node 31 21 10401 0x816814d9620f13e5

odd_table_node 31 22 10401 0xa4a21d3c72730307

odd_table_node 31 23 10401 0xd4678edaa26b90c1

end NavierStokes.Nonuniqueness.Ball
