/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The odd table kernel at nodes `0` to `7` of panel `32`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 32 0 10401 0x83f99dbf90187c88

odd_table_node 32 1 10401 0xfab81decf75e2022

odd_table_node 32 2 10401 0x337be468a6dcc095

odd_table_node 32 3 10401 0x9683da79724b12ce

odd_table_node 32 4 10401 0x3af03d32f03b34fb

odd_table_node 32 5 10401 0xe5ff8d004dc29935

odd_table_node 32 6 10401 0x00949f9d0cdc4ae1

odd_table_node 32 7 10401 0xfebded3bc73fc44c

end NavierStokes.Nonuniqueness.Ball
