/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The even table kernel at nodes `16` to `23` of panel `35`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 35 16 6081 0xe477b43afb167c88

even_table_node 35 17 6081 0x160793ac7110983b

even_table_node 35 18 6081 0x5a72f82d2dc5605b

even_table_node 35 19 6081 0x6b6835bb03038e92

even_table_node 35 20 6081 0xaaa0beaa18c42f3c

even_table_node 35 21 6081 0xede688e74b61b45e

even_table_node 35 22 6081 0xa2716e0cb019625d

even_table_node 35 23 6081 0xa752eee400a37010

end NavierStokes.Nonuniqueness.Ball
