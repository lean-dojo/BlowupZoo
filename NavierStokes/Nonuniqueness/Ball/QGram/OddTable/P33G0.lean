/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33

/-!
# The odd table kernel at nodes `0` to `31` of panel `33`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 33 0 10401 0xd21a49f8c7c8800c

odd_table_node 33 1 10401 0xc42bec6d95c1f18d

odd_table_node 33 2 10401 0x2f3ae990bafadb56

odd_table_node 33 3 10401 0x530cf990ec2900ee

odd_table_node 33 4 10401 0x585442c26b0e604b

odd_table_node 33 5 10401 0x02079ff30d3656e4

odd_table_node 33 6 10401 0xcc5605a61c6c4878

odd_table_node 33 7 10401 0x937298acca433663

odd_table_node 33 8 10401 0x29f063a74b18b962

odd_table_node 33 9 10401 0x6e1e654545682e62

odd_table_node 33 10 10401 0xdc628b426c016b8d

odd_table_node 33 11 10401 0xd6b64141ce1ae7d6

odd_table_node 33 12 10401 0x69eb27982924128a

odd_table_node 33 13 10401 0x53ad75635d17c808

odd_table_node 33 14 10401 0x6c3ec9f087087e10

odd_table_node 33 15 10401 0x543a2ef3b96b8c83

odd_table_node 33 16 10401 0x12cc62cd908f09a3

odd_table_node 33 17 10401 0x09d246de94de506b

odd_table_node 33 18 10401 0x49baf9b7ec4320ca

odd_table_node 33 19 10401 0x18b1980a810819dc

odd_table_node 33 20 10401 0x3aee88ba74563a93

odd_table_node 33 21 10401 0x7a07511fd4c51a62

odd_table_node 33 22 10401 0xdb5fc30b946b573c

odd_table_node 33 23 10401 0x14336b4618d60e26

odd_table_node 33 24 10401 0x19e7a32a15696cb8

odd_table_node 33 25 10401 0x4d4224fc5dd9f3de

odd_table_node 33 26 10401 0xe4f204e92405c13e

odd_table_node 33 27 10401 0xe6352033312dbc29

odd_table_node 33 28 10401 0xbb292c83650c7c1c

odd_table_node 33 29 10401 0xc879f559f786acff

odd_table_node 33 30 10401 0x82519bac7848b56c

odd_table_node 33 31 10401 0x64d70fd53a05dff6

end NavierStokes.Nonuniqueness.Ball
