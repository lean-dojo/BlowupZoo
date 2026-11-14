/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The odd table kernel at nodes `0` to `7` of panel `18`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 18 0 10401 0x0d759bfaa6de075a

odd_table_node 18 1 10401 0xb37ce236064920cc

odd_table_node 18 2 10401 0xf0b8de1b9ce76daf

odd_table_node 18 3 10401 0x6c83df6fb6103ef4

odd_table_node 18 4 10401 0x8bd61e61129f7afd

odd_table_node 18 5 10401 0xc2a62ee0f29f1d9b

odd_table_node 18 6 10401 0x07da71122442b7e5

odd_table_node 18 7 10401 0x9d845b38f880c668

end NavierStokes.Nonuniqueness.Ball
