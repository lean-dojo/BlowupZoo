/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 25 0 20001 0x13f479806485b2df

vel_cross_node velKernel 25 1 20001 0x432e28208b4efa91

vel_cross_node velKernel 25 2 20001 0x271bea7cee16be49

vel_cross_node velKernel 25 3 20001 0xe887e0d21e1817af

vel_cross_node velKernel 25 4 20001 0x59ca62f0597e1930

vel_cross_node velKernel 25 5 20001 0xfa8b9bd28be44860

vel_cross_node velKernel 25 6 20001 0x9f4eb687cb5af3da

vel_cross_node velKernel 25 7 20001 0x91c7621201e475fe

vel_cross_node velKernel 25 8 20001 0xb94dca065864387b

vel_cross_node velKernel 25 9 20001 0xc4917a649cad94c1

vel_cross_node velKernel 25 10 20001 0x7701bb82bcec420c

vel_cross_node velKernel 25 11 20001 0x2adb8ee7d5fccaa3

vel_cross_node velKernel 25 12 20001 0x8376a9aa4d43a653

vel_cross_node velKernel 25 13 20001 0x692445b47767aa88

vel_cross_node velKernel 25 14 20001 0xd83782dc4f6faa7b

vel_cross_node velKernel 25 15 20001 0x5f0cf7fff09dca8b

end NavierStokes.Nonuniqueness.Shifted.Lower
