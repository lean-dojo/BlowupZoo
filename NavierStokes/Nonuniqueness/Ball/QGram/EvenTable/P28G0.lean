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
# The even table kernel at nodes `0` to `15` of panel `28`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 28 0 6081 0x68f9e9c5868a8670

even_table_node 28 1 6081 0xebfdb014edb5529d

even_table_node 28 2 6081 0xe8bcec00a1102d92

even_table_node 28 3 6081 0x7d8d56565dd4f8ad

even_table_node 28 4 6081 0x247b9a4306d5fd8c

even_table_node 28 5 6081 0x8f68784a88695538

even_table_node 28 6 6081 0x5864d20e1e772e28

even_table_node 28 7 6081 0xbe8fec83f8256268

even_table_node 28 8 6081 0x473fafcbded2c522

even_table_node 28 9 6081 0xb2c0aa20270fa0ac

even_table_node 28 10 6081 0x550edcc9fa93de21

even_table_node 28 11 6081 0x2874eb51c8d7295e

even_table_node 28 12 6081 0xa9d18a05c96fa762

even_table_node 28 13 6081 0x198c8a61098f02c5

even_table_node 28 14 6081 0xa2f6fa03b70673e7

even_table_node 28 15 6081 0x67d0171e5ea99bbf

end NavierStokes.Nonuniqueness.Ball
