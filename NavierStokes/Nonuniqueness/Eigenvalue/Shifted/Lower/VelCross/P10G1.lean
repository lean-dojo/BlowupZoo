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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 16 20001 0xd2df7ad42420f78d

vel_cross_node velKernel 10 17 20001 0xa33421a54a14fbc1

vel_cross_node velKernel 10 18 20001 0x03fbd3755d4cd49b

vel_cross_node velKernel 10 19 20001 0xa64ab206528688ac

vel_cross_node velKernel 10 20 20001 0xa601e962cc509c94

vel_cross_node velKernel 10 21 20001 0xea51f5ecef465962

vel_cross_node velKernel 10 22 20001 0xa1096a4c24aa8af0

vel_cross_node velKernel 10 23 20001 0xf8b2e59f31f35369

vel_cross_node velKernel 10 24 20001 0x189f5c5a7759a7c4

vel_cross_node velKernel 10 25 20001 0xfa1960b6615fcd74

vel_cross_node velKernel 10 26 20001 0xac2d0a8de7fe26ba

vel_cross_node velKernel 10 27 20001 0xe096c6bd08d60877

vel_cross_node velKernel 10 28 20001 0x2e1b2bd35702743c

vel_cross_node velKernel 10 29 20001 0x41546652fb4cd29b

vel_cross_node velKernel 10 30 20001 0x782c445d6fc2b57e

vel_cross_node velKernel 10 31 20001 0xbc20227df0075146

end NavierStokes.Nonuniqueness.Shifted.Lower
