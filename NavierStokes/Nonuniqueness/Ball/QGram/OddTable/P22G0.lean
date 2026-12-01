/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22

/-!
# The odd table kernel at nodes `0` to `31` of panel `22`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 22 0 10401 0x749d17b0d1c516cf

odd_table_node 22 1 10401 0xb054f81714e528a9

odd_table_node 22 2 10401 0xad1b80e037dcb256

odd_table_node 22 3 10401 0xf8820e643644839d

odd_table_node 22 4 10401 0x696282af209e4ab0

odd_table_node 22 5 10401 0x19e41711a2b933ba

odd_table_node 22 6 10401 0x2abec791d8a2b7c5

odd_table_node 22 7 10401 0x931e9bc4bdd12115

odd_table_node 22 8 10401 0xe891d5792fb45688

odd_table_node 22 9 10401 0x765bfebac71e5173

odd_table_node 22 10 10401 0xe1dba8e57ab48d62

odd_table_node 22 11 10401 0x256ae54261964f3c

odd_table_node 22 12 10401 0x08f0adfd10c05440

odd_table_node 22 13 10401 0x45bfff4b6a5ecce7

odd_table_node 22 14 10401 0xa04251a3f39d6db8

odd_table_node 22 15 10401 0xa98c1fa0d58b7ab8

odd_table_node 22 16 10401 0x5ac0b48a71274289

odd_table_node 22 17 10401 0x7a5c33dea5bb1c64

odd_table_node 22 18 10401 0x5977d7bef093aef2

odd_table_node 22 19 10401 0xe84bcc2fe4e4937a

odd_table_node 22 20 10401 0xf8b365183b71e3e9

odd_table_node 22 21 10401 0x33b48142511b5ab2

odd_table_node 22 22 10401 0xea7721bc24b1f16a

odd_table_node 22 23 10401 0x72f728e285dbc512

odd_table_node 22 24 10401 0x8be83df4b73d2416

odd_table_node 22 25 10401 0xcd68af338192500f

odd_table_node 22 26 10401 0xd8cd487483cfe662

odd_table_node 22 27 10401 0x7893a9ccc32359dd

odd_table_node 22 28 10401 0xd3ab03fc5227fdaf

odd_table_node 22 29 10401 0x428654cdf1bd4fa9

odd_table_node 22 30 10401 0x2eda8ca4a53d2860

odd_table_node 22 31 10401 0x5ebd9b130fa71c76

end NavierStokes.Nonuniqueness.Ball
