/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `10`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 10 8 20001 0x99cf536c619fc10b

vel_cross_node velKernel 10 9 20001 0x1f726a6fbf30c5e8

vel_cross_node velKernel 10 10 20001 0x35a8a2a9528a519a

vel_cross_node velKernel 10 11 20001 0xf19feff29cebd4eb

vel_cross_node velKernel 10 12 20001 0x8611f98b9e0b0c3d

vel_cross_node velKernel 10 13 20001 0xf5b6f15b5d7ac590

vel_cross_node velKernel 10 14 20001 0x523e67411667f8b8

vel_cross_node velKernel 10 15 20001 0x064a78e79eeed5b8

end NavierStokes.Nonuniqueness.Shifted.Lower
