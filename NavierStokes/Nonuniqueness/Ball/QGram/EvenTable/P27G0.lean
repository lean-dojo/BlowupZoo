/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP27

/-!
# The even table kernel at nodes `0` to `7` of panel `27`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 27 0 6081 0xc6d87dd6c4409b19

even_table_node 27 1 6081 0x926670e48a48eaf9

even_table_node 27 2 6081 0xa265ab6e1adb2cba

even_table_node 27 3 6081 0x3dfd0dce0913abfe

even_table_node 27 4 6081 0x95f6c166629537c4

even_table_node 27 5 6081 0x27001e7b807a8f1a

even_table_node 27 6 6081 0x9125ffe1abdf18d0

even_table_node 27 7 6081 0x745082ee9668ffdd

end NavierStokes.Nonuniqueness.Ball
