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
# The odd table kernel at nodes `8` to `15` of panel `13`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 13 8 10401 0x7345ac5358aea751

odd_table_node 13 9 10401 0xbd4b36a0bf5f9f1e

odd_table_node 13 10 10401 0x85712ab321e13d32

odd_table_node 13 11 10401 0x425721227ae82c52

odd_table_node 13 12 10401 0x3e999e34daa89d3d

odd_table_node 13 13 10401 0x245f7605e0916580

odd_table_node 13 14 10401 0x8961ed10c790c963

odd_table_node 13 15 10401 0xe902e54c13170e4c

end NavierStokes.Nonuniqueness.Ball
