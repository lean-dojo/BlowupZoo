/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The odd table kernel at nodes `0` to `7` of panel `7`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 7 0 10401 0xc9c5a821b2110914

odd_table_node 7 1 10401 0xa5bc1cc7a6b5dcae

odd_table_node 7 2 10401 0x8688f0bbaff2dc72

odd_table_node 7 3 10401 0x90c66da6015d3fdd

odd_table_node 7 4 10401 0x58d4b64383244862

odd_table_node 7 5 10401 0xe45bdcce7ace248c

odd_table_node 7 6 10401 0x421e94f3ef20ba2f

odd_table_node 7 7 10401 0x0d9357931f580c6a

end NavierStokes.Nonuniqueness.Ball
