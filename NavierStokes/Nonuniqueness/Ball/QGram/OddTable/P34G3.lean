/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP34

/-!
# The odd table kernel at nodes `24` to `31` of panel `34`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 34 24 10401 0xd41898ce14cba628

odd_table_node 34 25 10401 0xfa9c84808bcc9898

odd_table_node 34 26 10401 0xf88af6474223b29f

odd_table_node 34 27 10401 0x3c37d9d114c24c70

odd_table_node 34 28 10401 0x3528523b04b0d2cc

odd_table_node 34 29 10401 0xdc63daa4426ba64d

odd_table_node 34 30 10401 0xb9c6dc93723d12ba

odd_table_node 34 31 10401 0xc29d983671996d37

end NavierStokes.Nonuniqueness.Ball
