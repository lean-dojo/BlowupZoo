/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The odd table kernel at nodes `0` to `7` of panel `15`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 15 0 10401 0x06969a159940fd32

odd_table_node 15 1 10401 0xefedf3d426b7f3de

odd_table_node 15 2 10401 0x553d49f0e2308228

odd_table_node 15 3 10401 0x5beaa70dc64c022a

odd_table_node 15 4 10401 0x591a10fa7ceb51b6

odd_table_node 15 5 10401 0xd27e9af201009d01

odd_table_node 15 6 10401 0x4b381e31fbd81d09

odd_table_node 15 7 10401 0x5f69df4eb837757d

end NavierStokes.Nonuniqueness.Ball
