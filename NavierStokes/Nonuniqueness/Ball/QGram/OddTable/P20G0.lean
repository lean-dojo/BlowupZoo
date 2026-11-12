/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The odd table kernel at nodes `0` to `7` of panel `20`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 20 0 10401 0x2bc4f5790f7c0b25

odd_table_node 20 1 10401 0x65ab510bdeaed3ad

odd_table_node 20 2 10401 0x6a3bbec31bfea9a4

odd_table_node 20 3 10401 0x386a0cb26f9c37b1

odd_table_node 20 4 10401 0x71408ff596f0ce88

odd_table_node 20 5 10401 0x0dd54899af61151e

odd_table_node 20 6 10401 0x3a0b3a0425f25cc3

odd_table_node 20 7 10401 0xa000734dffe3f9f2

end NavierStokes.Nonuniqueness.Ball
