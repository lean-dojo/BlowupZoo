/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 14 24 20001 0x372fe9bd48095a9f

vel_cross_node velKernel 14 25 20001 0xbbbc57be44cfa276

vel_cross_node velKernel 14 26 20001 0xcbf486cc44f89a04

vel_cross_node velKernel 14 27 20001 0x4380c3cfd41723d7

vel_cross_node velKernel 14 28 20001 0xe6984daa876d0605

vel_cross_node velKernel 14 29 20001 0x0b9c3a43e6378b20

vel_cross_node velKernel 14 30 20001 0xb1e2fa01770d9b23

vel_cross_node velKernel 14 31 20001 0x3e628330b06b43e5

end NavierStokes.Nonuniqueness.Shifted.Lower
