/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The odd table kernel at nodes `0` to `7` of panel `1`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 1 0 10401 0x33d740beda88a6b2

odd_table_node 1 1 10401 0xcb8a16f41c87effe

odd_table_node 1 2 10401 0xefe247fe8e1123db

odd_table_node 1 3 10401 0xb1da734ddac225b7

odd_table_node 1 4 10401 0x8f0edc1f12339116

odd_table_node 1 5 10401 0x3219d38227b77b5c

odd_table_node 1 6 10401 0x05f0a669eeac75b4

odd_table_node 1 7 10401 0xa813fa087a3b23ff

end NavierStokes.Nonuniqueness.Ball
