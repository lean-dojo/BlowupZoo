/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 24 20001 0x189f5c5a7759a7c4

vel_cross_node velKernel 10 25 20001 0xfa1960b6615fcd74

vel_cross_node velKernel 10 26 20001 0xac2d0a8de7fe26ba

vel_cross_node velKernel 10 27 20001 0xe096c6bd08d60877

vel_cross_node velKernel 10 28 20001 0x2e1b2bd35702743c

vel_cross_node velKernel 10 29 20001 0x41546652fb4cd29b

vel_cross_node velKernel 10 30 20001 0x782c445d6fc2b57e

vel_cross_node velKernel 10 31 20001 0xbc20227df0075146

end NavierStokes.Nonuniqueness.Shifted.Lower
