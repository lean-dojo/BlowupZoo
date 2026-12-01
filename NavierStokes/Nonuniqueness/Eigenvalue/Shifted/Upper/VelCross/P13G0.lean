/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP13
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `13`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 13 0 20001 0x8ce3b9548e122c1b

vel_cross_node velKernel 13 1 20001 0x8e6880751c83f0fe

vel_cross_node velKernel 13 2 20001 0x5cb3d67b682e77f6

vel_cross_node velKernel 13 3 20001 0x6249356cab769dd4

vel_cross_node velKernel 13 4 20001 0x64866e556acf329b

vel_cross_node velKernel 13 5 20001 0x8a0bef12c413509e

vel_cross_node velKernel 13 6 20001 0xab7d370f6b8a7389

vel_cross_node velKernel 13 7 20001 0xc2b7711d11754bf3

vel_cross_node velKernel 13 8 20001 0x43739be8b1601884

vel_cross_node velKernel 13 9 20001 0xea7ad448e3c96839

vel_cross_node velKernel 13 10 20001 0x3e93d8eeb8a456e8

vel_cross_node velKernel 13 11 20001 0xe6a6ef7ddc4289de

vel_cross_node velKernel 13 12 20001 0x21ff84eabd46e499

vel_cross_node velKernel 13 13 20001 0x95686529acebc9dc

vel_cross_node velKernel 13 14 20001 0x1102496171f45476

vel_cross_node velKernel 13 15 20001 0xd97a54bcf6645005

end NavierStokes.Nonuniqueness.Shifted.Upper
