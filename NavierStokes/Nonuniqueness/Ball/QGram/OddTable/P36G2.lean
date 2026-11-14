/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The odd table kernel at nodes `16` to `23` of panel `36`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 36 16 10401 0xe1f6d743c0e4e410

odd_table_node 36 17 10401 0x64bcf21fcfca9000

odd_table_node 36 18 10401 0x5f438db93015e633

odd_table_node 36 19 10401 0x0b2a93154deddf09

odd_table_node 36 20 10401 0x1887bc1e140132ea

odd_table_node 36 21 10401 0x6f6334abdae0642a

odd_table_node 36 22 10401 0x6025ef8ebd88c326

odd_table_node 36 23 10401 0x6bdbc68251e3b5bd

end NavierStokes.Nonuniqueness.Ball
