/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP23

/-!
# The odd table kernel at nodes `0` to `31` of panel `23`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 23 0 10401 0x63efb9274f7cfd19

odd_table_node 23 1 10401 0x9354ba32726418d3

odd_table_node 23 2 10401 0x28763444a189454d

odd_table_node 23 3 10401 0x8a4191e93ab16b1d

odd_table_node 23 4 10401 0xe19ae2dd87766989

odd_table_node 23 5 10401 0x355f9e66eed7f321

odd_table_node 23 6 10401 0xfbbd34cfc805255e

odd_table_node 23 7 10401 0x0697faadf8727358

odd_table_node 23 8 10401 0x55ba921ee24abc58

odd_table_node 23 9 10401 0xf2433b8aaf7b3eed

odd_table_node 23 10 10401 0x79814d67ca415fb2

odd_table_node 23 11 10401 0x8a4b6205f3293d1e

odd_table_node 23 12 10401 0x3e538766e727f1fc

odd_table_node 23 13 10401 0x9e51796b0d4c492e

odd_table_node 23 14 10401 0xdef20d7c1959880e

odd_table_node 23 15 10401 0x224da37712c7a590

odd_table_node 23 16 10401 0x8154d524b7c045aa

odd_table_node 23 17 10401 0x5977ae14da8b661b

odd_table_node 23 18 10401 0xf52359b470ccc090

odd_table_node 23 19 10401 0xe46630fa4504a988

odd_table_node 23 20 10401 0x921992362a54ed5e

odd_table_node 23 21 10401 0x833adecf90ac02c8

odd_table_node 23 22 10401 0x3f2d4693e1f4f952

odd_table_node 23 23 10401 0x66ffb8a9cb247281

odd_table_node 23 24 10401 0xb22e83d01eec2b6d

odd_table_node 23 25 10401 0x79aff489063b23f7

odd_table_node 23 26 10401 0xf92090aae022b4af

odd_table_node 23 27 10401 0x7a737a4ede5424ec

odd_table_node 23 28 10401 0x376706c1c5686879

odd_table_node 23 29 10401 0xa4d516f234c5e2c1

odd_table_node 23 30 10401 0xe751f8a0b34da428

odd_table_node 23 31 10401 0xd7747d643a53e65d

end NavierStokes.Nonuniqueness.Ball
