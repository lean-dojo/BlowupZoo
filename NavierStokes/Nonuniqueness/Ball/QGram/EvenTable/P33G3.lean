/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The even table kernel at nodes `24` to `31` of panel `33`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 33 24 6081 0x20e36622aae43145

even_table_node 33 25 6081 0x2296eaa41854a8f9

even_table_node 33 26 6081 0xa923e67640a22d68

even_table_node 33 27 6081 0xb9e5097fe1acd464

even_table_node 33 28 6081 0x02abd0a0a1e7c129

even_table_node 33 29 6081 0xb22e49e8efbc00c9

even_table_node 33 30 6081 0x6047b450ce9cec41

even_table_node 33 31 6081 0x689867b144d79255

end NavierStokes.Nonuniqueness.Ball
