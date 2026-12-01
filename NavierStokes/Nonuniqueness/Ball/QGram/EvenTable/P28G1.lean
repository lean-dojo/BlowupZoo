/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The even table kernel at nodes `16` to `31` of panel `28`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 28 16 6081 0x9d6fac22505f2f73

even_table_node 28 17 6081 0xe49eefc68230fbca

even_table_node 28 18 6081 0xaf91ab73d3dcbfba

even_table_node 28 19 6081 0xa2b1e2225a60128a

even_table_node 28 20 6081 0xb161696782a51c59

even_table_node 28 21 6081 0x348bcac531f6f8b2

even_table_node 28 22 6081 0x21bfa1bbf6cbbae5

even_table_node 28 23 6081 0x32ed5ef0ac4abc70

even_table_node 28 24 6081 0xddcaf5091e639b15

even_table_node 28 25 6081 0x7ffd7ad158c553f2

even_table_node 28 26 6081 0xf96e5fd0e46f26b9

even_table_node 28 27 6081 0x3f768127a2f11e0f

even_table_node 28 28 6081 0x66876f3d4e30e1bf

even_table_node 28 29 6081 0xd0a589118f2a8813

even_table_node 28 30 6081 0x2f225b87a34c7f15

even_table_node 28 31 6081 0xe87e9b0c54c34b1f

end NavierStokes.Nonuniqueness.Ball
