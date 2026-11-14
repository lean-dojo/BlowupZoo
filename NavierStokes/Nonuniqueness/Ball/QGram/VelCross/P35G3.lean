/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 35 24 20001 0x68df7bb2256a5882

vel_cross_node residualKernel 35 25 20001 0x705afe876a78a784

vel_cross_node residualKernel 35 26 20001 0x0255fb77a308be08

vel_cross_node residualKernel 35 27 20001 0x8ba4428acae3a9b0

vel_cross_node residualKernel 35 28 20001 0xc23b92c1d69e9b6a

vel_cross_node residualKernel 35 29 20001 0x2922e4bf94cb73fb

vel_cross_node residualKernel 35 30 20001 0x612df6e4739c8a7a

vel_cross_node residualKernel 35 31 20001 0x00fa92b17fb636e7

end NavierStokes.Nonuniqueness.Ball
