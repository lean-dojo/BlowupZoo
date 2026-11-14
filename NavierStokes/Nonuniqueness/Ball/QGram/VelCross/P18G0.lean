/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18

/-!
# The cross kernel against the frozen velocities at nodes `0` to `7` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 18 0 20001 0x372d278a8a36836d

vel_cross_node residualKernel 18 1 20001 0x98a6c6c0c8fb0004

vel_cross_node residualKernel 18 2 20001 0x21c02268eb0868e0

vel_cross_node residualKernel 18 3 20001 0xa30f88f7f2338cf7

vel_cross_node residualKernel 18 4 20001 0xcd4ae72a746324d2

vel_cross_node residualKernel 18 5 20001 0xa12b9d36e89e749a

vel_cross_node residualKernel 18 6 20001 0x788cdf414f9ab8d2

vel_cross_node residualKernel 18 7 20001 0xb07eb4cd80aa018c

end NavierStokes.Nonuniqueness.Ball
