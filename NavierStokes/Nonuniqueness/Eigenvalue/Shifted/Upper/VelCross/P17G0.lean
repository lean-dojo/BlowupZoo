/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 0 20001 0x16b04cf0130f3d86

vel_cross_node velKernel 17 1 20001 0xe98d2bfdaeaab10b

vel_cross_node velKernel 17 2 20001 0x559069858a3cc439

vel_cross_node velKernel 17 3 20001 0xa9666a3d728906cd

vel_cross_node velKernel 17 4 20001 0xce4e989e8bd80346

vel_cross_node velKernel 17 5 20001 0x190275eb969e59b1

vel_cross_node velKernel 17 6 20001 0x0bc1d56c5b8e34bf

vel_cross_node velKernel 17 7 20001 0xbd73891775eb8990

end NavierStokes.Nonuniqueness.Shifted.Upper
