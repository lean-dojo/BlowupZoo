/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The odd table kernel at nodes `24` to `31` of panel `6`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 6 24 10401 0x536d5ded013ee7da

odd_table_node 6 25 10401 0x1f8a0ba0e6691ae0

odd_table_node 6 26 10401 0xc1b641af68b65f77

odd_table_node 6 27 10401 0x5f567a6423ba5cf8

odd_table_node 6 28 10401 0x39b8749b2994b028

odd_table_node 6 29 10401 0xfff81d2f823a315c

odd_table_node 6 30 10401 0xa4a25b59fa066b59

odd_table_node 6 31 10401 0x0aac77dc6a60080c

end NavierStokes.Nonuniqueness.Ball
