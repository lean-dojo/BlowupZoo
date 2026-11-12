/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The odd table kernel at nodes `16` to `23` of panel `13`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 13 16 10401 0x38883b6cb2fbb517

odd_table_node 13 17 10401 0x24d1e69682aba62f

odd_table_node 13 18 10401 0x870095a223b2de45

odd_table_node 13 19 10401 0xebf24e9f8541d218

odd_table_node 13 20 10401 0x55116b9747bb1e6d

odd_table_node 13 21 10401 0x8cdb51dac4f0c956

odd_table_node 13 22 10401 0x5946ccefb4816bb5

odd_table_node 13 23 10401 0x00caecb2b0062b51

end NavierStokes.Nonuniqueness.Ball
