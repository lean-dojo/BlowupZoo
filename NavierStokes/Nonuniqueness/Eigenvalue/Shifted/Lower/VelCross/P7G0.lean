/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 0 20001 0x26b05442da115800

vel_cross_node velKernel 7 1 20001 0x6e1edd444df50878

vel_cross_node velKernel 7 2 20001 0x8841c5b1007bd507

vel_cross_node velKernel 7 3 20001 0xff41c09873282ec5

vel_cross_node velKernel 7 4 20001 0xe6b81fc4b1cd4d6b

vel_cross_node velKernel 7 5 20001 0xf877037be8b8b1f5

vel_cross_node velKernel 7 6 20001 0x4c3a9c8aabda8459

vel_cross_node velKernel 7 7 20001 0x5612cf53554f38c4

end NavierStokes.Nonuniqueness.Shifted.Lower
