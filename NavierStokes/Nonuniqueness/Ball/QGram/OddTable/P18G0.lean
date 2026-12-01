/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The odd table kernel at nodes `0` to `31` of panel `18`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 18 0 10401 0x0d759bfaa6de075a

odd_table_node 18 1 10401 0xb37ce236064920cc

odd_table_node 18 2 10401 0xf0b8de1b9ce76daf

odd_table_node 18 3 10401 0x6c83df6fb6103ef4

odd_table_node 18 4 10401 0x8bd61e61129f7afd

odd_table_node 18 5 10401 0xc2a62ee0f29f1d9b

odd_table_node 18 6 10401 0x07da71122442b7e5

odd_table_node 18 7 10401 0x9d845b38f880c668

odd_table_node 18 8 10401 0x185b9f25b3b2c2fc

odd_table_node 18 9 10401 0x21eb0881d072543d

odd_table_node 18 10 10401 0xc5ef9539636c414b

odd_table_node 18 11 10401 0x4e727fb39d0601ea

odd_table_node 18 12 10401 0x1c4683a278c94b29

odd_table_node 18 13 10401 0x925bb3176ad2bd0e

odd_table_node 18 14 10401 0x4b4ce69a32c685cc

odd_table_node 18 15 10401 0x50c6d8bce11ff054

odd_table_node 18 16 10401 0xa47a5ed54a311dba

odd_table_node 18 17 10401 0x420fbe60a8ee230c

odd_table_node 18 18 10401 0x4a6a9bbda1389241

odd_table_node 18 19 10401 0x10c800cf9f2e3d09

odd_table_node 18 20 10401 0x521d99f46da5a2a3

odd_table_node 18 21 10401 0x51ed73de99653791

odd_table_node 18 22 10401 0x3ebfcbe92d3c07b8

odd_table_node 18 23 10401 0xde9a67f3a4d6641a

odd_table_node 18 24 10401 0x263b1028c68125d3

odd_table_node 18 25 10401 0x6b99f16c59061f25

odd_table_node 18 26 10401 0xb841cc5129563748

odd_table_node 18 27 10401 0xe9dc4c952bf929e3

odd_table_node 18 28 10401 0xf8f2718d57d4f465

odd_table_node 18 29 10401 0xddd04b3903e2b9f1

odd_table_node 18 30 10401 0x1fb0964ba5cecc54

odd_table_node 18 31 10401 0x9dd2594946563a8b

end NavierStokes.Nonuniqueness.Ball
