/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27

/-!
# The odd table kernel at nodes `24` to `31` of panel `27`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 27 24 10401 0xb45412837e27aac6

odd_table_node 27 25 10401 0xa12944941f8a6a68

odd_table_node 27 26 10401 0x7dd83b3f5eb2eeab

odd_table_node 27 27 10401 0x08d641df15d2ce0c

odd_table_node 27 28 10401 0x064cf6ab59a5d628

odd_table_node 27 29 10401 0xa19882bda1a27222

odd_table_node 27 30 10401 0x3e939e38055884d2

odd_table_node 27 31 10401 0xcd4451401f8fb580

end NavierStokes.Nonuniqueness.Ball
