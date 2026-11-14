/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17

/-!
# The odd table kernel at nodes `8` to `15` of panel `17`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 17 8 10401 0x806497e9810d79ca

odd_table_node 17 9 10401 0x16282122604c29db

odd_table_node 17 10 10401 0xd0c0a749dd043da7

odd_table_node 17 11 10401 0xab7416737c32e631

odd_table_node 17 12 10401 0x6d94c7078290c31e

odd_table_node 17 13 10401 0x10cdf35b855de017

odd_table_node 17 14 10401 0xca5156fdfa644f09

odd_table_node 17 15 10401 0xecaf419bb196e783

end NavierStokes.Nonuniqueness.Ball
