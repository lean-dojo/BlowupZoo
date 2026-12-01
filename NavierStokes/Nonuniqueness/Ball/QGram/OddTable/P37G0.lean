/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37

/-!
# The odd table kernel at nodes `0` to `31` of panel `37`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 37 0 10401 0x940a18126d403780

odd_table_node 37 1 10401 0x1adb515644455fcc

odd_table_node 37 2 10401 0x8265ab42320237f1

odd_table_node 37 3 10401 0xa0654233efe6a17e

odd_table_node 37 4 10401 0xd55c4ce8c3c7d830

odd_table_node 37 5 10401 0x2dbf9824b5f0e313

odd_table_node 37 6 10401 0x3a422cd8f231b6ce

odd_table_node 37 7 10401 0x6ff377c05a3cf7e4

odd_table_node 37 8 10401 0x77e328bec66c16b0

odd_table_node 37 9 10401 0x0866338d3dd641aa

odd_table_node 37 10 10401 0x81bd0392da68c9b7

odd_table_node 37 11 10401 0xbb2751914aa85769

odd_table_node 37 12 10401 0x33a029d24cba6968

odd_table_node 37 13 10401 0x2dbcb3965b39dd3b

odd_table_node 37 14 10401 0x48f595b8bcba0eb0

odd_table_node 37 15 10401 0x234fe9e1e5b59eb1

odd_table_node 37 16 10401 0x394014d852d7d044

odd_table_node 37 17 10401 0x1759b5658177d032

odd_table_node 37 18 10401 0x7c29fc11e3686ef4

odd_table_node 37 19 10401 0x16a8d0ed2925aedf

odd_table_node 37 20 10401 0xfb0c0c6408997349

odd_table_node 37 21 10401 0x493d079b7582a5f7

odd_table_node 37 22 10401 0x52dfa08daf49d858

odd_table_node 37 23 10401 0x4b7b70117ec9fa23

odd_table_node 37 24 10401 0x57804c3f10cc4811

odd_table_node 37 25 10401 0x63df4e745ac9bbcc

odd_table_node 37 26 10401 0x20b9be3603f44403

odd_table_node 37 27 10401 0x01af831389807766

odd_table_node 37 28 10401 0xef2e4d10834ddc80

odd_table_node 37 29 10401 0x54895061ed634224

odd_table_node 37 30 10401 0x02d0912c83aca2e7

odd_table_node 37 31 10401 0xf9fd5193418513d1

end NavierStokes.Nonuniqueness.Ball
