/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The odd table kernel at nodes `24` to `31` of panel `37`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 37 24 10401 0x57804c3f10cc4811

odd_table_node 37 25 10401 0x63df4e745ac9bbcc

odd_table_node 37 26 10401 0x20b9be3603f44403

odd_table_node 37 27 10401 0x01af831389807766

odd_table_node 37 28 10401 0xef2e4d10834ddc80

odd_table_node 37 29 10401 0x54895061ed634224

odd_table_node 37 30 10401 0x02d0912c83aca2e7

odd_table_node 37 31 10401 0xf9fd5193418513d1

end NavierStokes.Nonuniqueness.Ball
