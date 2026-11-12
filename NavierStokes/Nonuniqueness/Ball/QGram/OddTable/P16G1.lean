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
# The odd table kernel at nodes `8` to `15` of panel `16`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 16 8 10401 0xe9bf1ec7a5c10b60

odd_table_node 16 9 10401 0x2b9b2d18b4f2ecc8

odd_table_node 16 10 10401 0x430fb49518cf445c

odd_table_node 16 11 10401 0xa171ada6eed82ec3

odd_table_node 16 12 10401 0xf1eb7cf9ff0990f6

odd_table_node 16 13 10401 0xcceba434bd0686ee

odd_table_node 16 14 10401 0x9b381b399ddcc851

odd_table_node 16 15 10401 0x96facde56debce75

end NavierStokes.Nonuniqueness.Ball
