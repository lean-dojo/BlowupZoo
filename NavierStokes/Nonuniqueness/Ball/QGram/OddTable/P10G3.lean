/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10

/-!
# The odd table kernel at nodes `24` to `31` of panel `10`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 10 24 10401 0xec99e1324af3e185

odd_table_node 10 25 10401 0x6e62ff73c0459522

odd_table_node 10 26 10401 0x4f485ce1b4f3f92a

odd_table_node 10 27 10401 0x1ddc45fcaa75c9f6

odd_table_node 10 28 10401 0xf991254d02da729c

odd_table_node 10 29 10401 0x2c33937783428986

odd_table_node 10 30 10401 0x5527edf13933b724

odd_table_node 10 31 10401 0x651d76d27fcbb421

end NavierStokes.Nonuniqueness.Ball
