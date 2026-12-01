/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP36

/-!
# The even table kernel at nodes `0` to `15` of panel `36`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 36 0 6081 0x8cf25c447490c6b5

even_table_node 36 1 6081 0x8d60f812830f7754

even_table_node 36 2 6081 0xf04ead04226423f9

even_table_node 36 3 6081 0x373f7e6364002855

even_table_node 36 4 6081 0xc16155279a73aa9d

even_table_node 36 5 6081 0xdde808ad41aa960c

even_table_node 36 6 6081 0xa18ee0236d4d5360

even_table_node 36 7 6081 0xdaf341cee41907c3

even_table_node 36 8 6081 0x7301a79a695b7938

even_table_node 36 9 6081 0x693cd180b198d3fc

even_table_node 36 10 6081 0x3c7f3a835f47c819

even_table_node 36 11 6081 0x35eaffa6c023dcd2

even_table_node 36 12 6081 0xd980ef80389e2b6a

even_table_node 36 13 6081 0xa1352f5390be4c78

even_table_node 36 14 6081 0xf58e797466376f76

even_table_node 36 15 6081 0xb9145eeed17f553a

end NavierStokes.Nonuniqueness.Ball
