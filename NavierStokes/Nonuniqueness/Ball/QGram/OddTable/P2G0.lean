/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2

/-!
# The odd table kernel at nodes `0` to `31` of panel `2`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 2 0 10401 0x377d10e9f4548513

odd_table_node 2 1 10401 0x1b1f48226414f13b

odd_table_node 2 2 10401 0x47e64ba48f8caf28

odd_table_node 2 3 10401 0xe12ac773a4be98ca

odd_table_node 2 4 10401 0x2d3fdaf6a9aa9744

odd_table_node 2 5 10401 0x6634550ace26a674

odd_table_node 2 6 10401 0x485f96f885d675f1

odd_table_node 2 7 10401 0x91ab5c2c57ada18e

odd_table_node 2 8 10401 0x499606f605a95773

odd_table_node 2 9 10401 0xecac181a9ff358c3

odd_table_node 2 10 10401 0x463df59fba2d6a34

odd_table_node 2 11 10401 0x1b58877044baee8d

odd_table_node 2 12 10401 0xe27ad35176fc7403

odd_table_node 2 13 10401 0xcff7e9ae25ebe27d

odd_table_node 2 14 10401 0x0817677e23a45d76

odd_table_node 2 15 10401 0xf0ce79f1fad9dd33

odd_table_node 2 16 10401 0xa4a94f5d68da177c

odd_table_node 2 17 10401 0xa73592eb3745fd14

odd_table_node 2 18 10401 0x6d0f97479e4e1365

odd_table_node 2 19 10401 0x0384a898f9bedb98

odd_table_node 2 20 10401 0xb034755f0a484613

odd_table_node 2 21 10401 0xe912f890d0a2fd7f

odd_table_node 2 22 10401 0x581df2c64598fb83

odd_table_node 2 23 10401 0xfa2233932a9f8a7f

odd_table_node 2 24 10401 0x3503928a0dee22c2

odd_table_node 2 25 10401 0x21f4aa22952f4a65

odd_table_node 2 26 10401 0x31ec2da3f7effebd

odd_table_node 2 27 10401 0x0a12816b73b2e69d

odd_table_node 2 28 10401 0xb20d2c3a811f3b39

odd_table_node 2 29 10401 0xf17ce1dfa3c0684f

odd_table_node 2 30 10401 0x7a6316bba5b7eb0d

odd_table_node 2 31 10401 0xe9cd5c1156dabe6e

end NavierStokes.Nonuniqueness.Ball
