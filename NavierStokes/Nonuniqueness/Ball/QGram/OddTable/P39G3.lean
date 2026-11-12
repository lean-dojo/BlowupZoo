/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39

/-!
# The odd table kernel at nodes `24` to `31` of panel `39`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 39 24 10401 0xad047cca684bda01

odd_table_node 39 25 10401 0xd82d389161644679

odd_table_node 39 26 10401 0x336930cc64d75ecc

odd_table_node 39 27 10401 0xc00f3388e90195aa

odd_table_node 39 28 10401 0x2e0f6d2e9ae64c54

odd_table_node 39 29 10401 0x7b712a921b852704

odd_table_node 39 30 10401 0x3e966cbadf58940f

odd_table_node 39 31 10401 0xcad8dc9cdc205013

end NavierStokes.Nonuniqueness.Ball
