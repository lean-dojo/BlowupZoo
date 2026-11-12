/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The even table kernel at nodes `0` to `7` of panel `36`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 36 0 6081 0x8cf25c447490c6b5

even_table_node 36 1 6081 0x8d60f812830f7754

even_table_node 36 2 6081 0xf04ead04226423f9

even_table_node 36 3 6081 0x373f7e6364002855

even_table_node 36 4 6081 0xc16155279a73aa9d

even_table_node 36 5 6081 0xdde808ad41aa960c

even_table_node 36 6 6081 0xa18ee0236d4d5360

even_table_node 36 7 6081 0xdaf341cee41907c3

end NavierStokes.Nonuniqueness.Ball
