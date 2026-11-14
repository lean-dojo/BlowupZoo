/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15

/-!
# The odd table kernel at nodes `24` to `31` of panel `15`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 15 24 10401 0x7a5d81e6968e67e4

odd_table_node 15 25 10401 0x3d65ad80900acf79

odd_table_node 15 26 10401 0xb975e8da124d806c

odd_table_node 15 27 10401 0xcc39050a298d2901

odd_table_node 15 28 10401 0x1cff9b3a29eb5308

odd_table_node 15 29 10401 0x5efd9b3d6dcf9067

odd_table_node 15 30 10401 0xbdf19aaf95f1ee41

odd_table_node 15 31 10401 0xd15b909773964605

end NavierStokes.Nonuniqueness.Ball
