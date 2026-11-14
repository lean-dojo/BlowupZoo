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
# The odd table kernel at nodes `8` to `15` of panel `6`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 6 8 10401 0x214e19e346c23354

odd_table_node 6 9 10401 0xf67ae9767d74ce86

odd_table_node 6 10 10401 0xf7d610c2d8ae56b0

odd_table_node 6 11 10401 0x46f1d281b864ebe0

odd_table_node 6 12 10401 0x6f905de7420a22c0

odd_table_node 6 13 10401 0x31968f7606bb37a1

odd_table_node 6 14 10401 0x7f835d0282238ec8

odd_table_node 6 15 10401 0xf181710eb4cc2255

end NavierStokes.Nonuniqueness.Ball
