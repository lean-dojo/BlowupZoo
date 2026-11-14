/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP30

/-!
# The even table kernel at nodes `16` to `23` of panel `30`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 30 16 6081 0x91c924748463c5f0

even_table_node 30 17 6081 0xadbab696d0e4bacc

even_table_node 30 18 6081 0xe5dbe93b47eb6a89

even_table_node 30 19 6081 0x48b564b0da1db176

even_table_node 30 20 6081 0x59061ac6e822b0ea

even_table_node 30 21 6081 0xffae37971655fce4

even_table_node 30 22 6081 0xa4ccb63a412848e3

even_table_node 30 23 6081 0xc3c62c0eb9eac814

end NavierStokes.Nonuniqueness.Ball
