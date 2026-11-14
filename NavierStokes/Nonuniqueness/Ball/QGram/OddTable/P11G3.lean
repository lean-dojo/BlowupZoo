/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The odd table kernel at nodes `24` to `31` of panel `11`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 11 24 10401 0x54902b47fb269098

odd_table_node 11 25 10401 0x4783806c5aa318a9

odd_table_node 11 26 10401 0x7d575b348e50217f

odd_table_node 11 27 10401 0xcfb8ca99bdc1fde5

odd_table_node 11 28 10401 0xd4d02930b3eefc0c

odd_table_node 11 29 10401 0x71ad8e5c3b4721ca

odd_table_node 11 30 10401 0x116761a66e13eef0

odd_table_node 11 31 10401 0x7623836fcadf3d7c

end NavierStokes.Nonuniqueness.Ball
