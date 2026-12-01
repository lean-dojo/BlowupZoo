/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP23

/-!
# The even table kernel at nodes `0` to `15` of panel `23`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 23 0 6081 0xbffff88a380bab49

even_table_node 23 1 6081 0xbbd22c3e0f896ef0

even_table_node 23 2 6081 0x4e4c322ac0e70c0e

even_table_node 23 3 6081 0x25732fd12d39a401

even_table_node 23 4 6081 0xcfe6073203aead78

even_table_node 23 5 6081 0x5c3b1687e9fa6125

even_table_node 23 6 6081 0x39ebbdb3fd3a2df7

even_table_node 23 7 6081 0x36b3460eae256a57

even_table_node 23 8 6081 0x18afe7f46f94d700

even_table_node 23 9 6081 0x43168baeba454961

even_table_node 23 10 6081 0xa3177f5261820ce4

even_table_node 23 11 6081 0xee392d5ec2d58e15

even_table_node 23 12 6081 0x35948022314d9097

even_table_node 23 13 6081 0xee833b9e1b3218e4

even_table_node 23 14 6081 0x7beed83d255080b8

even_table_node 23 15 6081 0x285406f1ef97cf25

end NavierStokes.Nonuniqueness.Ball
