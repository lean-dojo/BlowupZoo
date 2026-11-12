/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP28

/-!
# The even table kernel at nodes `16` to `23` of panel `28`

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

end NavierStokes.Nonuniqueness.Ball
