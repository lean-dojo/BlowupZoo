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
# The even table kernel at nodes `8` to `15` of panel `21`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 21 8 6081 0x7403fbff38e9e42e

even_table_node 21 9 6081 0xa24fad47c5227b86

even_table_node 21 10 6081 0x0f6304ebd3e11292

even_table_node 21 11 6081 0xf522fdd6395a2fef

even_table_node 21 12 6081 0x82f4a0c6b9ee6147

even_table_node 21 13 6081 0x4c98493ab06d7776

even_table_node 21 14 6081 0x3481c3a368eb8a6b

even_table_node 21 15 6081 0xfdc7f9cc58946382

end NavierStokes.Nonuniqueness.Ball
