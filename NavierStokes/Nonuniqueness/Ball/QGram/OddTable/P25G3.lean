/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25

/-!
# The odd table kernel at nodes `24` to `31` of panel `25`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 25 24 10401 0x2ed935233a2aa60c

odd_table_node 25 25 10401 0xda70824ac5f4ccf3

odd_table_node 25 26 10401 0x940ced49f4b89e11

odd_table_node 25 27 10401 0x03409f03c426f6c6

odd_table_node 25 28 10401 0x18042abf180de558

odd_table_node 25 29 10401 0x37ebdc5deb152943

odd_table_node 25 30 10401 0x9ce7c39b53c61870

odd_table_node 25 31 10401 0x5997e595469f2e2c

end NavierStokes.Nonuniqueness.Ball
