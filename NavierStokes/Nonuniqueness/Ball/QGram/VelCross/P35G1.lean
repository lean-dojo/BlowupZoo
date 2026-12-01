/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 35 16 20001 0x2a06d12abb1991a0

vel_cross_node residualKernel 35 17 20001 0x50ee7dc0527a805d

vel_cross_node residualKernel 35 18 20001 0x660c06c139d6a17d

vel_cross_node residualKernel 35 19 20001 0x51240e3337296d9f

vel_cross_node residualKernel 35 20 20001 0xeb0fd6b7b75b1b2e

vel_cross_node residualKernel 35 21 20001 0x782c8708afb08575

vel_cross_node residualKernel 35 22 20001 0x3cf043940240c27b

vel_cross_node residualKernel 35 23 20001 0x52c36de220109f80

vel_cross_node residualKernel 35 24 20001 0x68df7bb2256a5882

vel_cross_node residualKernel 35 25 20001 0x705afe876a78a784

vel_cross_node residualKernel 35 26 20001 0x0255fb77a308be08

vel_cross_node residualKernel 35 27 20001 0x8ba4428acae3a9b0

vel_cross_node residualKernel 35 28 20001 0xc23b92c1d69e9b6a

vel_cross_node residualKernel 35 29 20001 0x2922e4bf94cb73fb

vel_cross_node residualKernel 35 30 20001 0x612df6e4739c8a7a

vel_cross_node residualKernel 35 31 20001 0x00fa92b17fb636e7

end NavierStokes.Nonuniqueness.Ball
