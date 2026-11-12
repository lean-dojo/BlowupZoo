/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The odd table kernel at nodes `24` to `31` of panel `22`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 22 24 10401 0x8be83df4b73d2416

odd_table_node 22 25 10401 0xcd68af338192500f

odd_table_node 22 26 10401 0xd8cd487483cfe662

odd_table_node 22 27 10401 0x7893a9ccc32359dd

odd_table_node 22 28 10401 0xd3ab03fc5227fdaf

odd_table_node 22 29 10401 0x428654cdf1bd4fa9

odd_table_node 22 30 10401 0x2eda8ca4a53d2860

odd_table_node 22 31 10401 0x5ebd9b130fa71c76

end NavierStokes.Nonuniqueness.Ball
