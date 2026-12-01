/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `36`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 36 0 20001 0xcc97fd5cff2d3b15

vel_cross_node velKernel 36 1 20001 0x0678ef02c68db513

vel_cross_node velKernel 36 2 20001 0x9a0e1196ffd1d73b

vel_cross_node velKernel 36 3 20001 0x9d5e8ae758b8c4bd

vel_cross_node velKernel 36 4 20001 0x840582a69f5268c2

vel_cross_node velKernel 36 5 20001 0xda28c130c4090a16

vel_cross_node velKernel 36 6 20001 0x15d7abb8e26ec509

vel_cross_node velKernel 36 7 20001 0x0f1854db247a9a42

vel_cross_node velKernel 36 8 20001 0x752bbe59e214884d

vel_cross_node velKernel 36 9 20001 0xac6a9c7b71509046

vel_cross_node velKernel 36 10 20001 0x6f3c71af8e769043

vel_cross_node velKernel 36 11 20001 0xcc60b2ea584af66b

vel_cross_node velKernel 36 12 20001 0xf15c779b22d5f13c

vel_cross_node velKernel 36 13 20001 0xe408d50a5b712586

vel_cross_node velKernel 36 14 20001 0x12445cbadbe74bad

vel_cross_node velKernel 36 15 20001 0x6234102b141f56bd

end NavierStokes.Nonuniqueness.Shifted.Lower
