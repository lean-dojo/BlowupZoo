/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The odd table kernel at nodes `24` to `31` of panel `35`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 35 24 10401 0xbb63332896880331

odd_table_node 35 25 10401 0x7e0c5c9841825bbe

odd_table_node 35 26 10401 0x96ce97247a730454

odd_table_node 35 27 10401 0xf38e4a3e772bfa4d

odd_table_node 35 28 10401 0xa1155f2048f21f0a

odd_table_node 35 29 10401 0x2044d659a341eca6

odd_table_node 35 30 10401 0xc1dadd68ebff750d

odd_table_node 35 31 10401 0x30bc7b648dbe5887

end NavierStokes.Nonuniqueness.Ball
