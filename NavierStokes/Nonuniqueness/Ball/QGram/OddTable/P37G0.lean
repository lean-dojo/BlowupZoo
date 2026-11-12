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
# The odd table kernel at nodes `0` to `7` of panel `37`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 37 0 10401 0x940a18126d403780

odd_table_node 37 1 10401 0x1adb515644455fcc

odd_table_node 37 2 10401 0x8265ab42320237f1

odd_table_node 37 3 10401 0xa0654233efe6a17e

odd_table_node 37 4 10401 0xd55c4ce8c3c7d830

odd_table_node 37 5 10401 0x2dbf9824b5f0e313

odd_table_node 37 6 10401 0x3a422cd8f231b6ce

odd_table_node 37 7 10401 0x6ff377c05a3cf7e4

end NavierStokes.Nonuniqueness.Ball
