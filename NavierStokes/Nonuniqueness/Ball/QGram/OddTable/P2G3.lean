/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The odd table kernel at nodes `24` to `31` of panel `2`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 2 24 10401 0x3503928a0dee22c2

odd_table_node 2 25 10401 0x21f4aa22952f4a65

odd_table_node 2 26 10401 0x31ec2da3f7effebd

odd_table_node 2 27 10401 0x0a12816b73b2e69d

odd_table_node 2 28 10401 0xb20d2c3a811f3b39

odd_table_node 2 29 10401 0xf17ce1dfa3c0684f

odd_table_node 2 30 10401 0x7a6316bba5b7eb0d

odd_table_node 2 31 10401 0xe9cd5c1156dabe6e

end NavierStokes.Nonuniqueness.Ball
