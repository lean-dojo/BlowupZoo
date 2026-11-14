/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The odd table kernel at nodes `24` to `31` of panel `38`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 38 24 10401 0xa5a3c503b333c061

odd_table_node 38 25 10401 0x765d63a6531a1adc

odd_table_node 38 26 10401 0x4ded08ff39b037e4

odd_table_node 38 27 10401 0xfa6e25b35e09e03b

odd_table_node 38 28 10401 0xb51e900713d6408e

odd_table_node 38 29 10401 0xb5c28bf83d938234

odd_table_node 38 30 10401 0x66e20ea91228d088

odd_table_node 38 31 10401 0xa3161fa74d775b90

end NavierStokes.Nonuniqueness.Ball
