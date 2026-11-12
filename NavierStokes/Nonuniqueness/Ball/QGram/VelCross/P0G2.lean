/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0

/-!
# The cross kernel against the frozen velocities at nodes `16` to `23` of panel `0`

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

end NavierStokes.Nonuniqueness.Ball
