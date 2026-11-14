/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The odd table kernel at nodes `8` to `15` of panel `8`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 8 8 10401 0xfbf40d3ae1c5f769

odd_table_node 8 9 10401 0xe5a3c35e9a9f8e4f

odd_table_node 8 10 10401 0x5fd665454a7e29f2

odd_table_node 8 11 10401 0x3fc42fbe02c65ffe

odd_table_node 8 12 10401 0xcc372480d168a53c

odd_table_node 8 13 10401 0xc33fb4e1a3b3a5b4

odd_table_node 8 14 10401 0x58e3c427d91917ef

odd_table_node 8 15 10401 0x6152f9e17a76af0b

end NavierStokes.Nonuniqueness.Ball
