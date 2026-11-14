/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The odd table kernel at nodes `8` to `15` of panel `0`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 0 8 10401 0x281d89ad3337576c

odd_table_node 0 9 10401 0x862dea9d94a8f399

odd_table_node 0 10 10401 0xade42a43103f7bdc

odd_table_node 0 11 10401 0xb7449cca2344c268

odd_table_node 0 12 10401 0x0ee9c2529e44f1be

odd_table_node 0 13 10401 0x2d57c8d8efe60212

odd_table_node 0 14 10401 0x19599f833dcf793d

odd_table_node 0 15 10401 0x41480319d1d6ae8c

end NavierStokes.Nonuniqueness.Ball
