/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The odd table kernel at nodes `16` to `23` of panel `32`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 32 16 10401 0x953832be029aa9d6

odd_table_node 32 17 10401 0x86de0c9a11150dcc

odd_table_node 32 18 10401 0x2a925caa1970ce9a

odd_table_node 32 19 10401 0x640e665be7b06493

odd_table_node 32 20 10401 0xe7ce7bce08d13307

odd_table_node 32 21 10401 0x5c37d31d698e3322

odd_table_node 32 22 10401 0x7ff17cc6ab594ea8

odd_table_node 32 23 10401 0x6c99086a61015f1b

end NavierStokes.Nonuniqueness.Ball
