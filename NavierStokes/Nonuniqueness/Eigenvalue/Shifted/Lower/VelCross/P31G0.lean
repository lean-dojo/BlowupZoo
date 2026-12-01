/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `31`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 31 0 20001 0x4d6bf93c35ba099f

vel_cross_node velKernel 31 1 20001 0x5cc2b9dc3e539008

vel_cross_node velKernel 31 2 20001 0xd14c98bb845ef607

vel_cross_node velKernel 31 3 20001 0xe03b2dad0a7f8d09

vel_cross_node velKernel 31 4 20001 0xc02e6f00f33a57a3

vel_cross_node velKernel 31 5 20001 0x09d88ffce686c17e

vel_cross_node velKernel 31 6 20001 0x0ac73525cb7ac08a

vel_cross_node velKernel 31 7 20001 0x32be84f12453b350

vel_cross_node velKernel 31 8 20001 0x5105b3960533f078

vel_cross_node velKernel 31 9 20001 0xa89c44291ad9661a

vel_cross_node velKernel 31 10 20001 0x4413095b784c45f7

vel_cross_node velKernel 31 11 20001 0xbd8663b6c4c073bf

vel_cross_node velKernel 31 12 20001 0x53c4d4ef4b4328d4

vel_cross_node velKernel 31 13 20001 0x8fb477a8d544ced5

vel_cross_node velKernel 31 14 20001 0xd27bede60f37add8

vel_cross_node velKernel 31 15 20001 0xc2b0343815520d3f

end NavierStokes.Nonuniqueness.Shifted.Lower
