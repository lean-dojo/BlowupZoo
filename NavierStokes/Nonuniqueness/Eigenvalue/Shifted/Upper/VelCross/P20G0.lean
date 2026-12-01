/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP20
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `20`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 20 0 20001 0xd61e758d4530010c

vel_cross_node velKernel 20 1 20001 0x3955aa04accf0cb1

vel_cross_node velKernel 20 2 20001 0x577bf81de45976a1

vel_cross_node velKernel 20 3 20001 0x3986edc4afe849d8

vel_cross_node velKernel 20 4 20001 0x07adec9b28d5d523

vel_cross_node velKernel 20 5 20001 0x8ea0dda9318282eb

vel_cross_node velKernel 20 6 20001 0x4b03815d96c37ff9

vel_cross_node velKernel 20 7 20001 0xf17500db4f5b4077

vel_cross_node velKernel 20 8 20001 0x8465927937146d51

vel_cross_node velKernel 20 9 20001 0x98e2246db5e935cf

vel_cross_node velKernel 20 10 20001 0x81827b79cc5ce48f

vel_cross_node velKernel 20 11 20001 0xd298f964d541823f

vel_cross_node velKernel 20 12 20001 0x8702ccd3d5fb3c42

vel_cross_node velKernel 20 13 20001 0x6078c3b882c09fff

vel_cross_node velKernel 20 14 20001 0xf2f04e14adf70fb3

vel_cross_node velKernel 20 15 20001 0x320aad1965c02d9f

end NavierStokes.Nonuniqueness.Shifted.Upper
