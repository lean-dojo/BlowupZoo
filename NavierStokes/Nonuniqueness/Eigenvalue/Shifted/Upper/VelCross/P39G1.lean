/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 16 20001 0x7f7c77f963c1a597

vel_cross_node velKernel 39 17 20001 0x6adf182b00e475df

vel_cross_node velKernel 39 18 20001 0xd93c7e4419294eff

vel_cross_node velKernel 39 19 20001 0xc27c3a03f892b21a

vel_cross_node velKernel 39 20 20001 0x941b6220f54190da

vel_cross_node velKernel 39 21 20001 0xb3b39c295e8d6d71

vel_cross_node velKernel 39 22 20001 0x90c4b54b1f082efc

vel_cross_node velKernel 39 23 20001 0xa5e1f8264a23a389

vel_cross_node velKernel 39 24 20001 0xb2c2f8f0131dd005

vel_cross_node velKernel 39 25 20001 0x00bf3c39158f25f4

vel_cross_node velKernel 39 26 20001 0xac8ade5b1c6458cc

vel_cross_node velKernel 39 27 20001 0xfb834c2a7e129b80

vel_cross_node velKernel 39 28 20001 0x6dc18770491e7295

vel_cross_node velKernel 39 29 20001 0x764248801c79f7bd

vel_cross_node velKernel 39 30 20001 0x546679d6a5c7a97b

vel_cross_node velKernel 39 31 20001 0xdbae4b26ae60d48b

end NavierStokes.Nonuniqueness.Shifted.Upper
