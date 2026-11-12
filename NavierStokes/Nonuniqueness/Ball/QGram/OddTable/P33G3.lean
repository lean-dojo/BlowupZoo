/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The odd table kernel at nodes `24` to `31` of panel `33`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 33 24 10401 0x19e7a32a15696cb8

odd_table_node 33 25 10401 0x4d4224fc5dd9f3de

odd_table_node 33 26 10401 0xe4f204e92405c13e

odd_table_node 33 27 10401 0xe6352033312dbc29

odd_table_node 33 28 10401 0xbb292c83650c7c1c

odd_table_node 33 29 10401 0xc879f559f786acff

odd_table_node 33 30 10401 0x82519bac7848b56c

odd_table_node 33 31 10401 0x64d70fd53a05dff6

end NavierStokes.Nonuniqueness.Ball
