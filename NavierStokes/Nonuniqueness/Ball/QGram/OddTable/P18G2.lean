/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The odd table kernel at nodes `16` to `23` of panel `18`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 18 16 10401 0xa47a5ed54a311dba

odd_table_node 18 17 10401 0x420fbe60a8ee230c

odd_table_node 18 18 10401 0x4a6a9bbda1389241

odd_table_node 18 19 10401 0x10c800cf9f2e3d09

odd_table_node 18 20 10401 0x521d99f46da5a2a3

odd_table_node 18 21 10401 0x51ed73de99653791

odd_table_node 18 22 10401 0x3ebfcbe92d3c07b8

odd_table_node 18 23 10401 0xde9a67f3a4d6641a

end NavierStokes.Nonuniqueness.Ball
