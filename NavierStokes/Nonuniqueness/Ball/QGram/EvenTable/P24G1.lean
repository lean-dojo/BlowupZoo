/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP24

/-!
# The even table kernel at nodes `16` to `31` of panel `24`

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

even_table_node 24 24 6081 0xc4287aaacc79c0ed

even_table_node 24 25 6081 0xe4666cd330bc0c8b

even_table_node 24 26 6081 0x1c5730d5c48abcbf

even_table_node 24 27 6081 0x7b096ce11b48f6d3

even_table_node 24 28 6081 0x0cd8b6bf5b12f9a2

even_table_node 24 29 6081 0x89bc226fd02d8dd6

even_table_node 24 30 6081 0xc5d633bb09bee276

even_table_node 24 31 6081 0xc622bcb27c0f85be

end NavierStokes.Nonuniqueness.Ball
