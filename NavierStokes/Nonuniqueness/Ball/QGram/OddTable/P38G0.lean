/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38

/-!
# The odd table kernel at nodes `0` to `31` of panel `38`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 38 0 10401 0x654139d7dc1d240f

odd_table_node 38 1 10401 0x2b282f74c6d3abae

odd_table_node 38 2 10401 0x67de9cc9c676bde9

odd_table_node 38 3 10401 0xbae09acae2ab04f3

odd_table_node 38 4 10401 0x176a57f740c18881

odd_table_node 38 5 10401 0x480aca8f16550b6a

odd_table_node 38 6 10401 0x40796d4ff3a91300

odd_table_node 38 7 10401 0x4785567494c58726

odd_table_node 38 8 10401 0xf8e5364d276e2eee

odd_table_node 38 9 10401 0xa4ab7eb658391347

odd_table_node 38 10 10401 0xd197abed302e5f66

odd_table_node 38 11 10401 0x6159851028442bc0

odd_table_node 38 12 10401 0x5c4ca7c84775f5d5

odd_table_node 38 13 10401 0x4d9e9129256d3af7

odd_table_node 38 14 10401 0xabfdfad1cb3d283f

odd_table_node 38 15 10401 0x3561ca2304002817

odd_table_node 38 16 10401 0x1aa8a962d23d69e2

odd_table_node 38 17 10401 0x0a9ab8ffddda7e18

odd_table_node 38 18 10401 0xf97ba0556e22a936

odd_table_node 38 19 10401 0x8de007c757afefd3

odd_table_node 38 20 10401 0xfc4bd2bd8250ec31

odd_table_node 38 21 10401 0x459c4d5503bda934

odd_table_node 38 22 10401 0x030c94d165ddf042

odd_table_node 38 23 10401 0x24300b8c8f6a5298

odd_table_node 38 24 10401 0xa5a3c503b333c061

odd_table_node 38 25 10401 0x765d63a6531a1adc

odd_table_node 38 26 10401 0x4ded08ff39b037e4

odd_table_node 38 27 10401 0xfa6e25b35e09e03b

odd_table_node 38 28 10401 0xb51e900713d6408e

odd_table_node 38 29 10401 0xb5c28bf83d938234

odd_table_node 38 30 10401 0x66e20ea91228d088

odd_table_node 38 31 10401 0xa3161fa74d775b90

end NavierStokes.Nonuniqueness.Ball
