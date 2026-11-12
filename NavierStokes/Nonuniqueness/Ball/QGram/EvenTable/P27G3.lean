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
# The even table kernel at nodes `24` to `31` of panel `27`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 27 24 6081 0x6fdaf7da7b58147d

even_table_node 27 25 6081 0x32c58c3af4f750fd

even_table_node 27 26 6081 0x44289525c4a09aa9

even_table_node 27 27 6081 0x3ed9a2741c2a5a7d

even_table_node 27 28 6081 0xe71292742ed72aac

even_table_node 27 29 6081 0xe509eb986a8614ba

even_table_node 27 30 6081 0x17463d9f3630ba02

even_table_node 27 31 6081 0x5b6e4b160dc52cd7

end NavierStokes.Nonuniqueness.Ball
