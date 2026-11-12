/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The even table kernel at nodes `16` to `23` of panel `24`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 24 16 6081 0x6eb1e36ca83f3826

even_table_node 24 17 6081 0x4bf8705c330da5a3

even_table_node 24 18 6081 0xcec905b4c59cf0ed

even_table_node 24 19 6081 0x461d64277f8c7f00

even_table_node 24 20 6081 0x2d2bf7efef694360

even_table_node 24 21 6081 0x7f68310a9a03e8d1

even_table_node 24 22 6081 0x477739f860d98032

even_table_node 24 23 6081 0x93926b8bd0b98d09

end NavierStokes.Nonuniqueness.Ball
