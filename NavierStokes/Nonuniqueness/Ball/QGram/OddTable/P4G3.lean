/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The odd table kernel at nodes `24` to `31` of panel `4`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 4 24 10401 0xc0a914ae4941d9de

odd_table_node 4 25 10401 0xf9f2b4d3b8029ef7

odd_table_node 4 26 10401 0xc1c7db0d6bd1cdde

odd_table_node 4 27 10401 0xfefbe27d82b3d37b

odd_table_node 4 28 10401 0x83f64acc9af34a53

odd_table_node 4 29 10401 0xf0592313118eb946

odd_table_node 4 30 10401 0x7946dab13f37fb6b

odd_table_node 4 31 10401 0xcfbffac040249ba6

end NavierStokes.Nonuniqueness.Ball
