/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12

/-!
# The odd table kernel at nodes `16` to `23` of panel `12`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 12 16 10401 0x89a35957b60961bf

odd_table_node 12 17 10401 0x9031cfc0401f22e0

odd_table_node 12 18 10401 0xa9d41cd1c081e467

odd_table_node 12 19 10401 0x92302bceaeeb58ae

odd_table_node 12 20 10401 0x1c4c0d183b2a7948

odd_table_node 12 21 10401 0x5ab5677c92d302af

odd_table_node 12 22 10401 0x8f07750cd58cc33d

odd_table_node 12 23 10401 0x29e8088ce10f1a0c

end NavierStokes.Nonuniqueness.Ball
