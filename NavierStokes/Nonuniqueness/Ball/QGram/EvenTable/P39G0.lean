/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP39

/-!
# The even table kernel at nodes `0` to `7` of panel `39`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 39 0 6081 0x5e18c61b1903d1aa

even_table_node 39 1 6081 0x34b2f509fa1dc01a

even_table_node 39 2 6081 0x1c078a7990da6777

even_table_node 39 3 6081 0x3be36586f60cd276

even_table_node 39 4 6081 0xb5a99d2069613549

even_table_node 39 5 6081 0xf94b29e736bc1773

even_table_node 39 6 6081 0xcc010e5e8d919e86

even_table_node 39 7 6081 0x2fd6457e9d0859f3

end NavierStokes.Nonuniqueness.Ball
