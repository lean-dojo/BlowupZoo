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
# The odd table kernel at nodes `8` to `15` of panel `32`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 32 8 10401 0xf65cfba0ff21c3ca

odd_table_node 32 9 10401 0x2f3125270bc5db10

odd_table_node 32 10 10401 0x1b9384686a8eda21

odd_table_node 32 11 10401 0xaf9cb5cef8d50e1e

odd_table_node 32 12 10401 0xaf102a5ff7321cfe

odd_table_node 32 13 10401 0xacf0929502574d1b

odd_table_node 32 14 10401 0xe501e794729bcb4c

odd_table_node 32 15 10401 0x3e33a05c6740d80a

end NavierStokes.Nonuniqueness.Ball
