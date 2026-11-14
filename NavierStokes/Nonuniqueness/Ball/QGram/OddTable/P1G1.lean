/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1

/-!
# The odd table kernel at nodes `8` to `15` of panel `1`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 1 8 10401 0x44142a3d0683ec2f

odd_table_node 1 9 10401 0xb849a8d01717800e

odd_table_node 1 10 10401 0x7bad1b093ec886fd

odd_table_node 1 11 10401 0x66cd317400f1b3db

odd_table_node 1 12 10401 0xc7f2ebeac3c0e3d6

odd_table_node 1 13 10401 0x7086a7f6800c6f1f

odd_table_node 1 14 10401 0x860273f94a0a282b

odd_table_node 1 15 10401 0x7b6dfac799bc4256

end NavierStokes.Nonuniqueness.Ball
