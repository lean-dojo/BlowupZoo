/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The odd table kernel at nodes `24` to `31` of panel `31`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 31 24 10401 0x55a744c1018156fa

odd_table_node 31 25 10401 0x200390147566422a

odd_table_node 31 26 10401 0x101a1f487353fb54

odd_table_node 31 27 10401 0x9c3d1d87a86f062f

odd_table_node 31 28 10401 0x8112d792d6c2b2fc

odd_table_node 31 29 10401 0xb0eb14c0a1daad1f

odd_table_node 31 30 10401 0x79d4a18ceb1ebf76

odd_table_node 31 31 10401 0x64ab4c3142e64d4d

end NavierStokes.Nonuniqueness.Ball
