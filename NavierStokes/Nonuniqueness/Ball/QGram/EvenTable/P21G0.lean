/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP21

/-!
# The even table kernel at nodes `0` to `7` of panel `21`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 21 0 6081 0xe94439fe39944102

even_table_node 21 1 6081 0x15d0e09ae4b45101

even_table_node 21 2 6081 0xada0d7dc28bc3838

even_table_node 21 3 6081 0xc6ad1eaa74d78aff

even_table_node 21 4 6081 0x873cb4e23819063d

even_table_node 21 5 6081 0xca8bbcd4f67f4cf1

even_table_node 21 6 6081 0x10190ac48652f28e

even_table_node 21 7 6081 0xb783f5f037785e64

end NavierStokes.Nonuniqueness.Ball
