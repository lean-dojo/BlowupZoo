/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP24

/-!
# The odd table kernel at nodes `0` to `31` of panel `24`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 24 0 10401 0x7c3f175d67f13a4b

odd_table_node 24 1 10401 0x0bb26db6bc5abdbe

odd_table_node 24 2 10401 0x22e6799cdbec2e46

odd_table_node 24 3 10401 0xfb8e3effff3cd001

odd_table_node 24 4 10401 0x80c79eb3a9a3fb35

odd_table_node 24 5 10401 0xb53a48c6e2dfb00a

odd_table_node 24 6 10401 0x0a43a92e55248472

odd_table_node 24 7 10401 0x0b9d07559a0b8ec8

odd_table_node 24 8 10401 0xafd087646f4c530c

odd_table_node 24 9 10401 0x0475a529189022d9

odd_table_node 24 10 10401 0x9adaf30b393febe1

odd_table_node 24 11 10401 0xc394babf2b977a6a

odd_table_node 24 12 10401 0xf3b6f3a3fd7cfa2c

odd_table_node 24 13 10401 0x6f086213a62dffe8

odd_table_node 24 14 10401 0xf5d922670c89f17c

odd_table_node 24 15 10401 0x08d2346811b65370

odd_table_node 24 16 10401 0x0664e5eae86f8f75

odd_table_node 24 17 10401 0x9cf665b7fb71aa03

odd_table_node 24 18 10401 0x42f4e45f79ecad65

odd_table_node 24 19 10401 0x346d8a9717bcd738

odd_table_node 24 20 10401 0xb8fdf49a29abc70c

odd_table_node 24 21 10401 0x7dac1f4651cbad7e

odd_table_node 24 22 10401 0x38016d326ebdaeda

odd_table_node 24 23 10401 0x6e929c07de77fd5c

odd_table_node 24 24 10401 0xd89fa75b078cbc82

odd_table_node 24 25 10401 0x86b94f46db93b508

odd_table_node 24 26 10401 0x57e2ea3045d0e4df

odd_table_node 24 27 10401 0x685fce31f83fa466

odd_table_node 24 28 10401 0x52bb00a4af2ef783

odd_table_node 24 29 10401 0x88eef02450515570

odd_table_node 24 30 10401 0x0bf023cc7a2ee1e2

odd_table_node 24 31 10401 0x14145530b7a201e8

end NavierStokes.Nonuniqueness.Ball
