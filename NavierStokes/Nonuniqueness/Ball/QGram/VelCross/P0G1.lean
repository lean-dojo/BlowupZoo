/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 0 16 20001 0x8d3e5c1dde293ba5

vel_cross_node residualKernel 0 17 20001 0x7ade44ae73c68172

vel_cross_node residualKernel 0 18 20001 0x953e2a3938530c03

vel_cross_node residualKernel 0 19 20001 0x9295d975bac6ab34

vel_cross_node residualKernel 0 20 20001 0x00df2fc64323dff8

vel_cross_node residualKernel 0 21 20001 0x427d2c166264e962

vel_cross_node residualKernel 0 22 20001 0x751fcd1aede3b69f

vel_cross_node residualKernel 0 23 20001 0x8b0880eb1afe1bf4

vel_cross_node residualKernel 0 24 20001 0x228d53f878f571af

vel_cross_node residualKernel 0 25 20001 0xd4d9decc06491d75

vel_cross_node residualKernel 0 26 20001 0xd1d89f391821a173

vel_cross_node residualKernel 0 27 20001 0xf2ceb50fbeacfb1f

vel_cross_node residualKernel 0 28 20001 0x2284eb0fec0f50e0

vel_cross_node residualKernel 0 29 20001 0xd346a8ad3ffbca00

vel_cross_node residualKernel 0 30 20001 0x387098edfb53e66c

vel_cross_node residualKernel 0 31 20001 0xd7add9e4c8d3c78e

end NavierStokes.Nonuniqueness.Ball
