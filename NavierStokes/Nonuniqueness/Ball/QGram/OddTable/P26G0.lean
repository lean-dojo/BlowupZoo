/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The odd table kernel at nodes `0` to `7` of panel `26`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 26 0 10401 0xf42c2c32892fae5e

odd_table_node 26 1 10401 0x54e733c637514b94

odd_table_node 26 2 10401 0xce1f3eb62bbaabf5

odd_table_node 26 3 10401 0x1f5925f1c38beec2

odd_table_node 26 4 10401 0x18cb4224b54bc661

odd_table_node 26 5 10401 0x8da113d5e2e52ebf

odd_table_node 26 6 10401 0x6d9a7eafd2fa4901

odd_table_node 26 7 10401 0x23ff382451fcc2bf

end NavierStokes.Nonuniqueness.Ball
