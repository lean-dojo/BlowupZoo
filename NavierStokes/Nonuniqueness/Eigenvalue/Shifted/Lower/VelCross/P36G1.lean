/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 8 20001 0x752bbe59e214884d

vel_cross_node velKernel 36 9 20001 0xac6a9c7b71509046

vel_cross_node velKernel 36 10 20001 0x6f3c71af8e769043

vel_cross_node velKernel 36 11 20001 0xcc60b2ea584af66b

vel_cross_node velKernel 36 12 20001 0xf15c779b22d5f13c

vel_cross_node velKernel 36 13 20001 0xe408d50a5b712586

vel_cross_node velKernel 36 14 20001 0x12445cbadbe74bad

vel_cross_node velKernel 36 15 20001 0x6234102b141f56bd

end NavierStokes.Nonuniqueness.Shifted.Lower
