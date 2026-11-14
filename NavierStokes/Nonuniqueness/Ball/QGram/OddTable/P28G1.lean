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
# The odd table kernel at nodes `8` to `15` of panel `28`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 28 8 10401 0xd5ad33fbcac8b98e

odd_table_node 28 9 10401 0xa1a46abfc4266c02

odd_table_node 28 10 10401 0xd2e0dc6bfad66491

odd_table_node 28 11 10401 0x39c71a6ef58578a3

odd_table_node 28 12 10401 0x3f9e35656e3ae459

odd_table_node 28 13 10401 0xc995218497b96110

odd_table_node 28 14 10401 0x6387b351799d7ba8

odd_table_node 28 15 10401 0x7de901c43bf89fdf

end NavierStokes.Nonuniqueness.Ball
