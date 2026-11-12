/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP29

/-!
# The even table kernel at nodes `16` to `23` of panel `29`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 29 16 6081 0x0cc59c101643b22d

even_table_node 29 17 6081 0xbb2ddf74484d17c8

even_table_node 29 18 6081 0x64b87fbf1a617a34

even_table_node 29 19 6081 0x1c151534ccd7297b

even_table_node 29 20 6081 0xb3821522b9aaa3e1

even_table_node 29 21 6081 0x17c7ea82ab8b9e00

even_table_node 29 22 6081 0x5390401447ce2c7b

even_table_node 29 23 6081 0xe7f0966b1e214596

end NavierStokes.Nonuniqueness.Ball
