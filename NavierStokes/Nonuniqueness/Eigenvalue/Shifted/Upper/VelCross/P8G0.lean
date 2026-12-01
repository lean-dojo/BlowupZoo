/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 8 0 20001 0x22991dd32794d918

vel_cross_node velKernel 8 1 20001 0x7ba076517850537d

vel_cross_node velKernel 8 2 20001 0x061ab5f91fdb42a9

vel_cross_node velKernel 8 3 20001 0x72e7d3090dc3a331

vel_cross_node velKernel 8 4 20001 0xde13b48e938c5de2

vel_cross_node velKernel 8 5 20001 0x0d78bc1190796677

vel_cross_node velKernel 8 6 20001 0x1771c4c510d30bdf

vel_cross_node velKernel 8 7 20001 0xed492d013b453e17

vel_cross_node velKernel 8 8 20001 0x3f22b14c76ad215d

vel_cross_node velKernel 8 9 20001 0xd963a27ff9ae504c

vel_cross_node velKernel 8 10 20001 0x46a1d5fe8c4d7b4d

vel_cross_node velKernel 8 11 20001 0x31fc6c5642b162d5

vel_cross_node velKernel 8 12 20001 0x1124821b5179d105

vel_cross_node velKernel 8 13 20001 0x501cec0b817ac8d8

vel_cross_node velKernel 8 14 20001 0x44e6e9f8857d1f0b

vel_cross_node velKernel 8 15 20001 0x9af0f95a1f578b23

end NavierStokes.Nonuniqueness.Shifted.Upper
