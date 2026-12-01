/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP5

/-!
# The even table kernel at nodes `0` to `15` of panel `5`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 5 0 6081 0xb8816252d7945180

even_table_node 5 1 6081 0x2f089d89314a300a

even_table_node 5 2 6081 0x540d2ba5d82631f2

even_table_node 5 3 6081 0x232a1b43262f2b60

even_table_node 5 4 6081 0xd32ca4dcc56be40b

even_table_node 5 5 6081 0x9c066086728e25ac

even_table_node 5 6 6081 0xbb735743784f8656

even_table_node 5 7 6081 0x66e78ab6ec0ec9c0

even_table_node 5 8 6081 0x0ca2572f41d947d4

even_table_node 5 9 6081 0x7c733507404ab209

even_table_node 5 10 6081 0x383dda415aca2866

even_table_node 5 11 6081 0x73cc4030f2067193

even_table_node 5 12 6081 0x7c835c7bda81785c

even_table_node 5 13 6081 0x71f86ea48ee1df77

even_table_node 5 14 6081 0xc760a19979c7557d

even_table_node 5 15 6081 0x6e6f7fd826fd5bf9

end NavierStokes.Nonuniqueness.Ball
