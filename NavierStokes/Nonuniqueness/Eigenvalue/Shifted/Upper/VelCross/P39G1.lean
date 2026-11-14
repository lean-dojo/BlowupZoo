/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 8 20001 0xd7059c88802dcebe

vel_cross_node velKernel 39 9 20001 0x8ddd28843341f114

vel_cross_node velKernel 39 10 20001 0x6ec133c6b019cb10

vel_cross_node velKernel 39 11 20001 0xfa77708313597254

vel_cross_node velKernel 39 12 20001 0xfcd1aa86ad69870f

vel_cross_node velKernel 39 13 20001 0x143b93e03898187e

vel_cross_node velKernel 39 14 20001 0x1fa342781582db9f

vel_cross_node velKernel 39 15 20001 0xdc43d57bd9207def

end NavierStokes.Nonuniqueness.Shifted.Upper
