/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 16 20001 0x7ff909be12a9e728

vel_cross_node velKernel 27 17 20001 0xd4fa12712504c899

vel_cross_node velKernel 27 18 20001 0xd6d42733a69a3325

vel_cross_node velKernel 27 19 20001 0x2588a87aebf08a64

vel_cross_node velKernel 27 20 20001 0xe0633c8e8b9b1b94

vel_cross_node velKernel 27 21 20001 0xb209f769be88bdb3

vel_cross_node velKernel 27 22 20001 0x5bca332f60707341

vel_cross_node velKernel 27 23 20001 0x61feaaa06adcb4d6

vel_cross_node velKernel 27 24 20001 0x52a4e0ddd88ef3fc

vel_cross_node velKernel 27 25 20001 0x894852dd3b292b28

vel_cross_node velKernel 27 26 20001 0x9a82f7ed27aa1ff9

vel_cross_node velKernel 27 27 20001 0xd1f4f5bd4dff4433

vel_cross_node velKernel 27 28 20001 0x758fe76ae7869846

vel_cross_node velKernel 27 29 20001 0x775d1b4e4b27a1e0

vel_cross_node velKernel 27 30 20001 0x880d592448920433

vel_cross_node velKernel 27 31 20001 0x021d4a100d60f96b

end NavierStokes.Nonuniqueness.Shifted.Lower
