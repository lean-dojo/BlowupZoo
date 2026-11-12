/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP28

/-!
# The odd table kernel at nodes `0` to `7` of panel `28`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 28 0 10401 0x1e7bb0f9e5adf7dd

odd_table_node 28 1 10401 0x1372ed5e1f30ee91

odd_table_node 28 2 10401 0x31c3b0add8691f84

odd_table_node 28 3 10401 0xae0077662a03531c

odd_table_node 28 4 10401 0xf9301aa3d862e3b7

odd_table_node 28 5 10401 0xbdf55cb65f2ec1b5

odd_table_node 28 6 10401 0xc782063b467d0f6d

odd_table_node 28 7 10401 0x40f841252ed64f90

end NavierStokes.Nonuniqueness.Ball
