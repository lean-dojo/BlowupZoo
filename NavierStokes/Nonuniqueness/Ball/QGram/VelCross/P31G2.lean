/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 31 16 20001 0xe7a0887cd258fafb

vel_cross_node residualKernel 31 17 20001 0x5b7a85394594965c

vel_cross_node residualKernel 31 18 20001 0xbbcc6c5e3cb703ad

vel_cross_node residualKernel 31 19 20001 0x5617e5b727762df9

vel_cross_node residualKernel 31 20 20001 0x13aeabf34754a164

vel_cross_node residualKernel 31 21 20001 0x9ff3566b7dd075df

vel_cross_node residualKernel 31 22 20001 0x00f2fa755d9fd779

vel_cross_node residualKernel 31 23 20001 0xa2339262da730389

end NavierStokes.Nonuniqueness.Ball
