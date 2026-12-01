/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 16 20001 0xe1ef49da6e441afa

vel_cross_node velKernel 9 17 20001 0x632934393e920189

vel_cross_node velKernel 9 18 20001 0xd0c7841c3109d4a3

vel_cross_node velKernel 9 19 20001 0xee2bf61d6511fae9

vel_cross_node velKernel 9 20 20001 0xed69d13d0b4034aa

vel_cross_node velKernel 9 21 20001 0x243b9c7d5ed4df3a

vel_cross_node velKernel 9 22 20001 0x672837c81a3026ca

vel_cross_node velKernel 9 23 20001 0xfb69cf0958f28d57

vel_cross_node velKernel 9 24 20001 0x63b5cb00fa0bc140

vel_cross_node velKernel 9 25 20001 0x53958b61740673f7

vel_cross_node velKernel 9 26 20001 0xda9947c0a95f99d1

vel_cross_node velKernel 9 27 20001 0x4bbd2616ffc942e0

vel_cross_node velKernel 9 28 20001 0x6d3f1a2183274ee7

vel_cross_node velKernel 9 29 20001 0x2e268880ce3c9545

vel_cross_node velKernel 9 30 20001 0x34f43e61f3061835

vel_cross_node velKernel 9 31 20001 0xa7dc1106cd90f910

end NavierStokes.Nonuniqueness.Shifted.Upper
