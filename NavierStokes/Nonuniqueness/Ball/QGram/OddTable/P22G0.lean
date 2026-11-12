/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The odd table kernel at nodes `0` to `7` of panel `22`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 22 0 10401 0x749d17b0d1c516cf

odd_table_node 22 1 10401 0xb054f81714e528a9

odd_table_node 22 2 10401 0xad1b80e037dcb256

odd_table_node 22 3 10401 0xf8820e643644839d

odd_table_node 22 4 10401 0x696282af209e4ab0

odd_table_node 22 5 10401 0x19e41711a2b933ba

odd_table_node 22 6 10401 0x2abec791d8a2b7c5

odd_table_node 22 7 10401 0x931e9bc4bdd12115

end NavierStokes.Nonuniqueness.Ball
