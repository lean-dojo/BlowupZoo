/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3

/-!
# The odd table kernel at nodes `0` to `7` of panel `3`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 3 0 10401 0xbb59d69429498ab6

odd_table_node 3 1 10401 0x30100f04b118fda8

odd_table_node 3 2 10401 0xa8a0a843b0077fdf

odd_table_node 3 3 10401 0x08080ee03288b5b1

odd_table_node 3 4 10401 0xce63216f99d70e43

odd_table_node 3 5 10401 0xf8fed3e3f05cab2d

odd_table_node 3 6 10401 0xa06a97e6b49120d1

odd_table_node 3 7 10401 0xa74e7d5a47beefeb

end NavierStokes.Nonuniqueness.Ball
