/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The odd table kernel at nodes `0` to `7` of panel `6`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 6 0 10401 0x80ed017d9e68d190

odd_table_node 6 1 10401 0x6f8f9c013ada5eb6

odd_table_node 6 2 10401 0x3b91baa814400043

odd_table_node 6 3 10401 0x09d89dfe2337c8b4

odd_table_node 6 4 10401 0x4a4b1d2adeea8860

odd_table_node 6 5 10401 0x342d5d75264552d1

odd_table_node 6 6 10401 0xaf7dd98cabf476b0

odd_table_node 6 7 10401 0x9279f7e8729ce00d

end NavierStokes.Nonuniqueness.Ball
