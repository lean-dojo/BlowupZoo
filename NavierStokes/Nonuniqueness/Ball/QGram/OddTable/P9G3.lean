/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9

/-!
# The odd table kernel at nodes `24` to `31` of panel `9`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 9 24 10401 0xc301b97aadb15d4d

odd_table_node 9 25 10401 0xf31bd9c41b4f8fa3

odd_table_node 9 26 10401 0x953a4be9e7d2c3d1

odd_table_node 9 27 10401 0x48e6ec9bed246afb

odd_table_node 9 28 10401 0x63f9c9a21f567e42

odd_table_node 9 29 10401 0x9e833783e4b06610

odd_table_node 9 30 10401 0x026d0de50d0042ca

odd_table_node 9 31 10401 0x11797cbb7361df88

end NavierStokes.Nonuniqueness.Ball
