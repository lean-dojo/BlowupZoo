/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `27`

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

end NavierStokes.Nonuniqueness.Shifted.Lower
