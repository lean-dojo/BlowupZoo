/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The odd table kernel at nodes `0` to `7` of panel `31`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 31 0 10401 0x7a92ca26ee489b43

odd_table_node 31 1 10401 0x6cf172eff4dda315

odd_table_node 31 2 10401 0xea41e10587cfdb74

odd_table_node 31 3 10401 0xc05b313963f972e5

odd_table_node 31 4 10401 0x3eab5fad9985ce7e

odd_table_node 31 5 10401 0x8448166356cf8e52

odd_table_node 31 6 10401 0x87004b5f464aed65

odd_table_node 31 7 10401 0x8e6f4d243ec55e74

end NavierStokes.Nonuniqueness.Ball
