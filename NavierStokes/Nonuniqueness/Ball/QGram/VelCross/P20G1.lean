/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 20 8 20001 0x94f4181038bb5d11

vel_cross_node residualKernel 20 9 20001 0xdf8aa4d754ae755f

vel_cross_node residualKernel 20 10 20001 0x229e967f3389442b

vel_cross_node residualKernel 20 11 20001 0xddda4c7d42453ce8

vel_cross_node residualKernel 20 12 20001 0xfc758c784ac7f121

vel_cross_node residualKernel 20 13 20001 0x25ccca36537845e6

vel_cross_node residualKernel 20 14 20001 0xafb87d663ca0c46a

vel_cross_node residualKernel 20 15 20001 0x96ee01ba5c4aaf89

end NavierStokes.Nonuniqueness.Ball
