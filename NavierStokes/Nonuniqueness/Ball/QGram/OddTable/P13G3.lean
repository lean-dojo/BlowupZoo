/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13

/-!
# The odd table kernel at nodes `24` to `31` of panel `13`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 13 24 10401 0xf532eedf48e55efa

odd_table_node 13 25 10401 0xea68201bd46f86c8

odd_table_node 13 26 10401 0x2c03f6dab0ffe2bd

odd_table_node 13 27 10401 0x51973a528ca654df

odd_table_node 13 28 10401 0xbc8e00033e176bcf

odd_table_node 13 29 10401 0x82e60218953cb587

odd_table_node 13 30 10401 0xe84403477a649400

odd_table_node 13 31 10401 0xeb61da1f53b3b59c

end NavierStokes.Nonuniqueness.Ball
