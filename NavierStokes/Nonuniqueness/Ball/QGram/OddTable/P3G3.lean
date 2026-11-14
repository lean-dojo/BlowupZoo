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
# The odd table kernel at nodes `24` to `31` of panel `3`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 3 24 10401 0x2f423be0e59c2c2e

odd_table_node 3 25 10401 0x734aa2cd9e16f9c5

odd_table_node 3 26 10401 0xa706dd47582b378a

odd_table_node 3 27 10401 0xec67ce5b1a824150

odd_table_node 3 28 10401 0x938ee59c8823682b

odd_table_node 3 29 10401 0x170958ce375ef9a5

odd_table_node 3 30 10401 0x6c8ab958deb5c925

odd_table_node 3 31 10401 0xb5c6bde7c74608e3

end NavierStokes.Nonuniqueness.Ball
