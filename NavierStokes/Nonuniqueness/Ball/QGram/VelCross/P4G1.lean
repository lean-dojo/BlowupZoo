/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 4 8 20001 0x55859c9e220f4fee

vel_cross_node residualKernel 4 9 20001 0x02bc5db02cd46512

vel_cross_node residualKernel 4 10 20001 0xc6bbf550a0d12f7b

vel_cross_node residualKernel 4 11 20001 0x364c3aef51037e9f

vel_cross_node residualKernel 4 12 20001 0x88a7d363d030c33c

vel_cross_node residualKernel 4 13 20001 0xb08f9f1622c21615

vel_cross_node residualKernel 4 14 20001 0xbe76c4368058d925

vel_cross_node residualKernel 4 15 20001 0x172f59919fc8cae8

end NavierStokes.Nonuniqueness.Ball
