/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP31
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 8 20001 0x5105b3960533f078

vel_cross_node velKernel 31 9 20001 0xa89c44291ad9661a

vel_cross_node velKernel 31 10 20001 0x4413095b784c45f7

vel_cross_node velKernel 31 11 20001 0xbd8663b6c4c073bf

vel_cross_node velKernel 31 12 20001 0x53c4d4ef4b4328d4

vel_cross_node velKernel 31 13 20001 0x8fb477a8d544ced5

vel_cross_node velKernel 31 14 20001 0xd27bede60f37add8

vel_cross_node velKernel 31 15 20001 0xc2b0343815520d3f

end NavierStokes.Nonuniqueness.Shifted.Lower
