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
# The odd table kernel at nodes `24` to `31` of panel `36`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 36 24 10401 0x64cfb78eaa9bbcb5

odd_table_node 36 25 10401 0x041ec5a894a4535c

odd_table_node 36 26 10401 0x0b0337e8d231bcc9

odd_table_node 36 27 10401 0x9106cbdb3db4edac

odd_table_node 36 28 10401 0x420399911e91ce21

odd_table_node 36 29 10401 0x98b03fa7002f9720

odd_table_node 36 30 10401 0x11d7d3e38a5d824e

odd_table_node 36 31 10401 0xc621a65b5878af2e

end NavierStokes.Nonuniqueness.Ball
