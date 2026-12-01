/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The odd table kernel at nodes `0` to `31` of panel `35`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 35 0 10401 0x8d6b5093fecff5cc

odd_table_node 35 1 10401 0x43e1dc4cdd20deb4

odd_table_node 35 2 10401 0xeb87363576f2d1fc

odd_table_node 35 3 10401 0x3011ffb31d5b625d

odd_table_node 35 4 10401 0xabbf9d79c0e261ee

odd_table_node 35 5 10401 0x24feea0c443b12d2

odd_table_node 35 6 10401 0xbaf5e3c64672bc55

odd_table_node 35 7 10401 0x182bbab366d1688f

odd_table_node 35 8 10401 0x6b940d84c0325b7e

odd_table_node 35 9 10401 0x6d583b1b363d8773

odd_table_node 35 10 10401 0xa723ba04903f0a0e

odd_table_node 35 11 10401 0x8ce714872cc42121

odd_table_node 35 12 10401 0xd1c486ee03396030

odd_table_node 35 13 10401 0x1bfe511aff432955

odd_table_node 35 14 10401 0x92fdda758e3ff0d1

odd_table_node 35 15 10401 0xef8e8aa0c95668a2

odd_table_node 35 16 10401 0x7a788a2e3e2ebe32

odd_table_node 35 17 10401 0xb03576d87fe53a88

odd_table_node 35 18 10401 0x6b4750c858c4c253

odd_table_node 35 19 10401 0xaee3e5a2f5496a75

odd_table_node 35 20 10401 0xec0932bba349b017

odd_table_node 35 21 10401 0xe600abd89848d4bf

odd_table_node 35 22 10401 0x4e0ff8e3076060e0

odd_table_node 35 23 10401 0x1e52a626bfae24a0

odd_table_node 35 24 10401 0xbb63332896880331

odd_table_node 35 25 10401 0x7e0c5c9841825bbe

odd_table_node 35 26 10401 0x96ce97247a730454

odd_table_node 35 27 10401 0xf38e4a3e772bfa4d

odd_table_node 35 28 10401 0xa1155f2048f21f0a

odd_table_node 35 29 10401 0x2044d659a341eca6

odd_table_node 35 30 10401 0xc1dadd68ebff750d

odd_table_node 35 31 10401 0x30bc7b648dbe5887

end NavierStokes.Nonuniqueness.Ball
