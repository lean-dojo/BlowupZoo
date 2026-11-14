/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The odd table kernel at nodes `24` to `31` of panel `17`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 17 24 10401 0x7306366712f35a14

odd_table_node 17 25 10401 0x43f55e91c6dddb39

odd_table_node 17 26 10401 0x55d82b6e5b62ae86

odd_table_node 17 27 10401 0xa4d6a4a50333fea0

odd_table_node 17 28 10401 0x656f67a714cc3994

odd_table_node 17 29 10401 0x97b0da2f87b441f6

odd_table_node 17 30 10401 0xa93dac4b57deb31d

odd_table_node 17 31 10401 0x953edc3d43070b40

end NavierStokes.Nonuniqueness.Ball
