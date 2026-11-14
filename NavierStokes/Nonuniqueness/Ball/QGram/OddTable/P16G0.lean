/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16

/-!
# The odd table kernel at nodes `0` to `7` of panel `16`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 16 0 10401 0x013abe4285fd3128

odd_table_node 16 1 10401 0x35e01a8fe7fba226

odd_table_node 16 2 10401 0xd5796df7d2e9a722

odd_table_node 16 3 10401 0xc109fe75f5521ceb

odd_table_node 16 4 10401 0x0e5eb6f51affdc49

odd_table_node 16 5 10401 0xb464d62fd39eab06

odd_table_node 16 6 10401 0x712ecb23c8e06251

odd_table_node 16 7 10401 0xd59437604d66cce3

end NavierStokes.Nonuniqueness.Ball
