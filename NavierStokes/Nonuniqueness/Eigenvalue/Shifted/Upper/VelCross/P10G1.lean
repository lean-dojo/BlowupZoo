/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 16 20001 0xde2bdc1209eea4e5

vel_cross_node velKernel 10 17 20001 0x5a2fea91e7fdd3dd

vel_cross_node velKernel 10 18 20001 0x922453f2641faf8f

vel_cross_node velKernel 10 19 20001 0x6c06a71e5f210fc0

vel_cross_node velKernel 10 20 20001 0xfd61fbf897adb39f

vel_cross_node velKernel 10 21 20001 0xc5d8eac61fa99011

vel_cross_node velKernel 10 22 20001 0x531cf389faef92a2

vel_cross_node velKernel 10 23 20001 0x32bc7676f596747a

vel_cross_node velKernel 10 24 20001 0x91df86ce59871f42

vel_cross_node velKernel 10 25 20001 0x0a98271227b0344a

vel_cross_node velKernel 10 26 20001 0xc41ec214efe53f58

vel_cross_node velKernel 10 27 20001 0x4802eaf0dd3ab75e

vel_cross_node velKernel 10 28 20001 0x3479a1f77808364a

vel_cross_node velKernel 10 29 20001 0x5e7fa16b5692896c

vel_cross_node velKernel 10 30 20001 0x5eaf2eac26073a28

vel_cross_node velKernel 10 31 20001 0x4962243e94e88a5e

end NavierStokes.Nonuniqueness.Shifted.Upper
