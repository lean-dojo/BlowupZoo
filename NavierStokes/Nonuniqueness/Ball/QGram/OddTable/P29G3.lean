/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The odd table kernel at nodes `24` to `31` of panel `29`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 29 24 10401 0xba19748a6857e82b

odd_table_node 29 25 10401 0x6f26af497d8a4391

odd_table_node 29 26 10401 0x5f11870413b4bd3b

odd_table_node 29 27 10401 0xc9064861703fbbfe

odd_table_node 29 28 10401 0x34f36fd2116de791

odd_table_node 29 29 10401 0x4f14b9f2f34c9c3d

odd_table_node 29 30 10401 0x3286947e90db67f1

odd_table_node 29 31 10401 0x190ee3b2068529e3

end NavierStokes.Nonuniqueness.Ball
