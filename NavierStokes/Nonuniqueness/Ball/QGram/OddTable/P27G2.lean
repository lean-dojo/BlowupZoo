/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The odd table kernel at nodes `16` to `23` of panel `27`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 27 16 10401 0xb364141b72f86100

odd_table_node 27 17 10401 0xface1c76a9bbd765

odd_table_node 27 18 10401 0x151709ba7ffce966

odd_table_node 27 19 10401 0x6fdaa214baab5891

odd_table_node 27 20 10401 0x5b1b4b1d74456295

odd_table_node 27 21 10401 0x3aa04b65d771df17

odd_table_node 27 22 10401 0x2c2e6c47af7231f5

odd_table_node 27 23 10401 0xdc70b657963000b6

end NavierStokes.Nonuniqueness.Ball
