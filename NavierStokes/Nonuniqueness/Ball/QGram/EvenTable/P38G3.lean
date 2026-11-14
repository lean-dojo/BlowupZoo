/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The even table kernel at nodes `24` to `31` of panel `38`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 38 24 6081 0x7b6c6ae176f31530

even_table_node 38 25 6081 0x4c2f289b7e15e873

even_table_node 38 26 6081 0xafa9208281c54830

even_table_node 38 27 6081 0x77b44f80e6c8b3af

even_table_node 38 28 6081 0xcaea5270e1028963

even_table_node 38 29 6081 0xe8acf74a491c6822

even_table_node 38 30 6081 0x4ca76618fba739e0

even_table_node 38 31 6081 0x3e863c31ccaafe17

end NavierStokes.Nonuniqueness.Ball
