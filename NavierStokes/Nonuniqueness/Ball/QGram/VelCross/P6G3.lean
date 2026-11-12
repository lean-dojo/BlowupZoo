/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 6 24 20001 0xd107be215019e26c

vel_cross_node residualKernel 6 25 20001 0x2a32fdc8f2f404fe

vel_cross_node residualKernel 6 26 20001 0x92113b07402a31a9

vel_cross_node residualKernel 6 27 20001 0x3a08502498c1d984

vel_cross_node residualKernel 6 28 20001 0x2fd0c94762ca105e

vel_cross_node residualKernel 6 29 20001 0x3f3b94909794d99e

vel_cross_node residualKernel 6 30 20001 0x062d286a6d9d820b

vel_cross_node residualKernel 6 31 20001 0xf38e2c47407f7329

end NavierStokes.Nonuniqueness.Ball
