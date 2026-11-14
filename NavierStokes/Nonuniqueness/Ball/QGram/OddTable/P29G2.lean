/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29

/-!
# The odd table kernel at nodes `16` to `23` of panel `29`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 29 16 10401 0xaa403fcd9b737e09

odd_table_node 29 17 10401 0x228f79522e8aa4f6

odd_table_node 29 18 10401 0x88b4ba20b453fba6

odd_table_node 29 19 10401 0x5186c58d0a22e3d9

odd_table_node 29 20 10401 0xe1b1ab3dd535240e

odd_table_node 29 21 10401 0x412c70bd33ed6b46

odd_table_node 29 22 10401 0x73ae9c920555cc75

odd_table_node 29 23 10401 0xe565757250305037

end NavierStokes.Nonuniqueness.Ball
