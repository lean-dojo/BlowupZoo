/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26

/-!
# The odd table kernel at nodes `0` to `31` of panel `26`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 26 0 10401 0xf42c2c32892fae5e

odd_table_node 26 1 10401 0x54e733c637514b94

odd_table_node 26 2 10401 0xce1f3eb62bbaabf5

odd_table_node 26 3 10401 0x1f5925f1c38beec2

odd_table_node 26 4 10401 0x18cb4224b54bc661

odd_table_node 26 5 10401 0x8da113d5e2e52ebf

odd_table_node 26 6 10401 0x6d9a7eafd2fa4901

odd_table_node 26 7 10401 0x23ff382451fcc2bf

odd_table_node 26 8 10401 0x8ad5a5d71d9ef2ff

odd_table_node 26 9 10401 0x5770feffa9e4d1c4

odd_table_node 26 10 10401 0x22bc751375e636b4

odd_table_node 26 11 10401 0xa44c16bddedc32a0

odd_table_node 26 12 10401 0x7af2569a37ce39f4

odd_table_node 26 13 10401 0x737be64652d16cfc

odd_table_node 26 14 10401 0xd16a3612551abf69

odd_table_node 26 15 10401 0x5633e0bdc91039b6

odd_table_node 26 16 10401 0xfa24da8f69071c79

odd_table_node 26 17 10401 0x3c245b52726c6574

odd_table_node 26 18 10401 0x0312d3cde0511edb

odd_table_node 26 19 10401 0x3c4880f42fe8f2c8

odd_table_node 26 20 10401 0x5c18ec271395f969

odd_table_node 26 21 10401 0x70cf7f365e248c9f

odd_table_node 26 22 10401 0xfe36222ae55ca1b0

odd_table_node 26 23 10401 0x754227152ce4def3

odd_table_node 26 24 10401 0x591a2eec14a99685

odd_table_node 26 25 10401 0x6e96d619cd2465fa

odd_table_node 26 26 10401 0x682c38af8d926da1

odd_table_node 26 27 10401 0x98468e0475c2f9c8

odd_table_node 26 28 10401 0x10d92221b09b1f9b

odd_table_node 26 29 10401 0xc213be223f2115f7

odd_table_node 26 30 10401 0x1318b0ef91fd40ee

odd_table_node 26 31 10401 0x7fcd277da5b20806

end NavierStokes.Nonuniqueness.Ball
