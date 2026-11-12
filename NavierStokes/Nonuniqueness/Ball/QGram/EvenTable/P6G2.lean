/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP6

/-!
# The even table kernel at nodes `16` to `23` of panel `6`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 6 16 6081 0x88608f4af2985c73

even_table_node 6 17 6081 0x286ce93ada38239c

even_table_node 6 18 6081 0xdbefcf8cd6a1c2db

even_table_node 6 19 6081 0x90d05093f76e77c8

even_table_node 6 20 6081 0x6c17e628dcf40f77

even_table_node 6 21 6081 0x92fce7dd42289fb0

even_table_node 6 22 6081 0xe0666d99a996d331

even_table_node 6 23 6081 0x6cfc3d47c5ca8fd8

end NavierStokes.Nonuniqueness.Ball
