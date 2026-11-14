/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP19

/-!
# The even table kernel at nodes `24` to `31` of panel `19`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 19 24 6081 0x3ed1f57134c4cfc6

even_table_node 19 25 6081 0x5009d8a722cdb580

even_table_node 19 26 6081 0xf0e34d4eba5237f5

even_table_node 19 27 6081 0xe63214d99c838227

even_table_node 19 28 6081 0x73ef4f3fce910d96

even_table_node 19 29 6081 0x26a6501a44eaa480

even_table_node 19 30 6081 0xc587e3b1bea40b9d

even_table_node 19 31 6081 0x1961dd40da3d54c0

end NavierStokes.Nonuniqueness.Ball
