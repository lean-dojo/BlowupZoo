/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8

/-!
# The cross kernel against the frozen velocities at nodes `24` to `31` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 8 24 20001 0xd987912b0151e696

vel_cross_node residualKernel 8 25 20001 0xcd93c1b59a9fe955

vel_cross_node residualKernel 8 26 20001 0x912a768f428f255a

vel_cross_node residualKernel 8 27 20001 0x8a8a699fbd55d175

vel_cross_node residualKernel 8 28 20001 0x2b8990431ee0467a

vel_cross_node residualKernel 8 29 20001 0x7bf81eb8677163b3

vel_cross_node residualKernel 8 30 20001 0x4ca1c598e1317e8e

vel_cross_node residualKernel 8 31 20001 0x05a2c7cf094c1123

end NavierStokes.Nonuniqueness.Ball
