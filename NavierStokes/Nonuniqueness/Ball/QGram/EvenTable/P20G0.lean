/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP20

/-!
# The even table kernel at nodes `0` to `15` of panel `20`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 20 0 6081 0x147998b62898f401

even_table_node 20 1 6081 0x0359187a442234d7

even_table_node 20 2 6081 0x6685759aaeebba76

even_table_node 20 3 6081 0xcec1b4344fa302f0

even_table_node 20 4 6081 0x39481010295ca6a6

even_table_node 20 5 6081 0x34e4f8a6c581683e

even_table_node 20 6 6081 0x7f983f6fafdede93

even_table_node 20 7 6081 0x9b47ac94b777d967

even_table_node 20 8 6081 0x4d8b13bcbb18a559

even_table_node 20 9 6081 0xb36edb8ade31df64

even_table_node 20 10 6081 0x2d343e6c2c8c7529

even_table_node 20 11 6081 0x03f3531e89b808c6

even_table_node 20 12 6081 0x6172aae533b4bcc3

even_table_node 20 13 6081 0x2a83796aa5c553b9

even_table_node 20 14 6081 0x5d8c7c3a8efaacd1

even_table_node 20 15 6081 0xfd815cb876dab771

end NavierStokes.Nonuniqueness.Ball
