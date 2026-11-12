/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP18

/-!
# The even table kernel at nodes `8` to `15` of panel `18`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 18 8 6081 0x0dfcd5a6bac0e67f

even_table_node 18 9 6081 0xf36a70383ea6930d

even_table_node 18 10 6081 0xc2aceefc6f51b671

even_table_node 18 11 6081 0x844129822400e9c6

even_table_node 18 12 6081 0xaffa5bb60d74cd5d

even_table_node 18 13 6081 0xd34e3c9d240f97d0

even_table_node 18 14 6081 0xcdf04ebc97348c80

even_table_node 18 15 6081 0x2ad5469a3aa33631

end NavierStokes.Nonuniqueness.Ball
