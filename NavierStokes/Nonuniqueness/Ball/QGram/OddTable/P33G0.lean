/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The odd table kernel at nodes `0` to `7` of panel `33`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 33 0 10401 0xd21a49f8c7c8800c

odd_table_node 33 1 10401 0xc42bec6d95c1f18d

odd_table_node 33 2 10401 0x2f3ae990bafadb56

odd_table_node 33 3 10401 0x530cf990ec2900ee

odd_table_node 33 4 10401 0x585442c26b0e604b

odd_table_node 33 5 10401 0x02079ff30d3656e4

odd_table_node 33 6 10401 0xcc5605a61c6c4878

odd_table_node 33 7 10401 0x937298acca433663

end NavierStokes.Nonuniqueness.Ball
