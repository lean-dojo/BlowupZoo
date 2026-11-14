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
# The odd table kernel at nodes `8` to `15` of panel `35`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 35 8 10401 0x6b940d84c0325b7e

odd_table_node 35 9 10401 0x6d583b1b363d8773

odd_table_node 35 10 10401 0xa723ba04903f0a0e

odd_table_node 35 11 10401 0x8ce714872cc42121

odd_table_node 35 12 10401 0xd1c486ee03396030

odd_table_node 35 13 10401 0x1bfe511aff432955

odd_table_node 35 14 10401 0x92fdda758e3ff0d1

odd_table_node 35 15 10401 0xef8e8aa0c95668a2

end NavierStokes.Nonuniqueness.Ball
