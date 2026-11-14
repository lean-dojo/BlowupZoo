/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The odd table kernel at nodes `8` to `15` of panel `39`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 39 8 10401 0x964f3019053012fc

odd_table_node 39 9 10401 0x8bf8725aa42633d5

odd_table_node 39 10 10401 0x497eba779f1ec0c0

odd_table_node 39 11 10401 0x69a3859f5d1662c1

odd_table_node 39 12 10401 0xfd37493b43310433

odd_table_node 39 13 10401 0xaa4b97694440f9ac

odd_table_node 39 14 10401 0x9ab3f396914960b0

odd_table_node 39 15 10401 0x8d8fc4e53ba04883

end NavierStokes.Nonuniqueness.Ball
