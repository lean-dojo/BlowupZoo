/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5

/-!
# The odd table kernel at nodes `8` to `15` of panel `5`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 5 8 10401 0x29f8471a8bcf8c75

odd_table_node 5 9 10401 0x61c8237b03094c12

odd_table_node 5 10 10401 0xef8de37a778ca77b

odd_table_node 5 11 10401 0xaa3afc636a9c6c3f

odd_table_node 5 12 10401 0x4b817fae4f19f1ca

odd_table_node 5 13 10401 0xd16cdbc149d697d7

odd_table_node 5 14 10401 0x9d49c8a21b8eccb7

odd_table_node 5 15 10401 0xc9195cd4891a90e7

end NavierStokes.Nonuniqueness.Ball
