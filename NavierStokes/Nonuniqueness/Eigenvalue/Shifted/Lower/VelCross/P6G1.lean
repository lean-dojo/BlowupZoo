/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 8 20001 0xeb01c6f3d0d1e4d7

vel_cross_node velKernel 6 9 20001 0xc4b1c5338fccd5b6

vel_cross_node velKernel 6 10 20001 0x5e5c3598cc07fed6

vel_cross_node velKernel 6 11 20001 0x3b3aeac8e5778b62

vel_cross_node velKernel 6 12 20001 0xd46713387e756e87

vel_cross_node velKernel 6 13 20001 0x30d07974702fb87e

vel_cross_node velKernel 6 14 20001 0xd9f04b1622418f12

vel_cross_node velKernel 6 15 20001 0xb0942c1e87ed6afc

end NavierStokes.Nonuniqueness.Shifted.Lower
