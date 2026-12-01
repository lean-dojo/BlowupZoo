/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTableNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36

/-!
# The odd table kernel at nodes `0` to `31` of panel `36`

The `odd_table_node` commands of `OddTableNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (oddBallTablesOf oddBallPacked)

odd_table_node 36 0 10401 0x74f5a3d380364f3d

odd_table_node 36 1 10401 0x02712294256df471

odd_table_node 36 2 10401 0x6916fc7629ff938d

odd_table_node 36 3 10401 0x34a1870d1419c177

odd_table_node 36 4 10401 0xb4f1977d1842fddd

odd_table_node 36 5 10401 0x706289b029c363a7

odd_table_node 36 6 10401 0xd3b07f9182727043

odd_table_node 36 7 10401 0x427cc5f1e4b2da44

odd_table_node 36 8 10401 0x2d77f6c235decad8

odd_table_node 36 9 10401 0x17ef2bb8609305b8

odd_table_node 36 10 10401 0xb0125d9d86b36c10

odd_table_node 36 11 10401 0xf86c27bda8655cbb

odd_table_node 36 12 10401 0xf61d8680dbe1d37f

odd_table_node 36 13 10401 0x95349d5d84c15448

odd_table_node 36 14 10401 0x1266cd09956668ad

odd_table_node 36 15 10401 0x00e183f779a4176e

odd_table_node 36 16 10401 0xe1f6d743c0e4e410

odd_table_node 36 17 10401 0x64bcf21fcfca9000

odd_table_node 36 18 10401 0x5f438db93015e633

odd_table_node 36 19 10401 0x0b2a93154deddf09

odd_table_node 36 20 10401 0x1887bc1e140132ea

odd_table_node 36 21 10401 0x6f6334abdae0642a

odd_table_node 36 22 10401 0x6025ef8ebd88c326

odd_table_node 36 23 10401 0x6bdbc68251e3b5bd

odd_table_node 36 24 10401 0x64cfb78eaa9bbcb5

odd_table_node 36 25 10401 0x041ec5a894a4535c

odd_table_node 36 26 10401 0x0b0337e8d231bcc9

odd_table_node 36 27 10401 0x9106cbdb3db4edac

odd_table_node 36 28 10401 0x420399911e91ce21

odd_table_node 36 29 10401 0x98b03fa7002f9720

odd_table_node 36 30 10401 0x11d7d3e38a5d824e

odd_table_node 36 31 10401 0xc621a65b5878af2e

end NavierStokes.Nonuniqueness.Ball
