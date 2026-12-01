/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP38

/-!
# The even table kernel at nodes `16` to `31` of panel `38`

The `even_table_node` commands of `EvenTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight ballPRows)

even_table_node 38 16 6081 0x911aad18c6fa84a1

even_table_node 38 17 6081 0xa59a89808a280b47

even_table_node 38 18 6081 0x3a3da5d426c021aa

even_table_node 38 19 6081 0x1e9da9878371117f

even_table_node 38 20 6081 0x4b59091a956a246c

even_table_node 38 21 6081 0x2fc723c844509362

even_table_node 38 22 6081 0xc83d6070bfb2b297

even_table_node 38 23 6081 0xf2fca1f5db638cdc

even_table_node 38 24 6081 0x7b6c6ae176f31530

even_table_node 38 25 6081 0x4c2f289b7e15e873

even_table_node 38 26 6081 0xafa9208281c54830

even_table_node 38 27 6081 0x77b44f80e6c8b3af

even_table_node 38 28 6081 0xcaea5270e1028963

even_table_node 38 29 6081 0xe8acf74a491c6822

even_table_node 38 30 6081 0x4ca76618fba739e0

even_table_node 38 31 6081 0x3e863c31ccaafe17

end NavierStokes.Nonuniqueness.Ball
