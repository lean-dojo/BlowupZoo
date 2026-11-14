/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32

/-!
# The cross kernel against the frozen velocities at nodes `8` to `15` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 32 8 20001 0x3169f583e3a68538

vel_cross_node residualKernel 32 9 20001 0xfa118de1431d4502

vel_cross_node residualKernel 32 10 20001 0xee6969e47e38a84e

vel_cross_node residualKernel 32 11 20001 0xbce53a042afd5bdd

vel_cross_node residualKernel 32 12 20001 0x9af8a83d6ea51c8b

vel_cross_node residualKernel 32 13 20001 0x2114ac159a0926dc

vel_cross_node residualKernel 32 14 20001 0xa8c8128dd8785d62

vel_cross_node residualKernel 32 15 20001 0xb9367ae625abca55

end NavierStokes.Nonuniqueness.Ball
