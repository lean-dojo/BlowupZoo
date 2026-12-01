/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7

/-!
# The odd table kernel at nodes `0` to `31` of panel `7`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 7 0 10401 0xc9c5a821b2110914

odd_table_node 7 1 10401 0xa5bc1cc7a6b5dcae

odd_table_node 7 2 10401 0x8688f0bbaff2dc72

odd_table_node 7 3 10401 0x90c66da6015d3fdd

odd_table_node 7 4 10401 0x58d4b64383244862

odd_table_node 7 5 10401 0xe45bdcce7ace248c

odd_table_node 7 6 10401 0x421e94f3ef20ba2f

odd_table_node 7 7 10401 0x0d9357931f580c6a

odd_table_node 7 8 10401 0xf3a06e6aefa48636

odd_table_node 7 9 10401 0xee041716472b4ae9

odd_table_node 7 10 10401 0x8b7f2fa9558df599

odd_table_node 7 11 10401 0xd30b5cc149cd6e02

odd_table_node 7 12 10401 0x6f99e47d283bdec2

odd_table_node 7 13 10401 0xc4717c4eb907d247

odd_table_node 7 14 10401 0xf611e8fdd4f4ede8

odd_table_node 7 15 10401 0xd188c0fbcfad9608

odd_table_node 7 16 10401 0x1a5eca50e3fa55e1

odd_table_node 7 17 10401 0x79c1ecff37af8337

odd_table_node 7 18 10401 0xbe7ac28665b7c812

odd_table_node 7 19 10401 0xed8a2120f4bad357

odd_table_node 7 20 10401 0xd9ce2b0751e8c23f

odd_table_node 7 21 10401 0x9a40b3514afe8221

odd_table_node 7 22 10401 0xb8b7280cf2401317

odd_table_node 7 23 10401 0x24e3c912dcd09089

odd_table_node 7 24 10401 0x0a7a1cccb4fcca26

odd_table_node 7 25 10401 0x971c83c62985d03f

odd_table_node 7 26 10401 0x2d9e72d234a2c8f8

odd_table_node 7 27 10401 0x5ecf066ac8d15dc6

odd_table_node 7 28 10401 0x7684272be29d562c

odd_table_node 7 29 10401 0x576ed3f978c4c3fc

odd_table_node 7 30 10401 0xcabba7090274297d

odd_table_node 7 31 10401 0xdb939f798d0c2a32

end NavierStokes.Nonuniqueness.Ball
