/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 8 20001 0xc8aef3ac0299ebbd

vel_cross_node velKernel 38 9 20001 0xa16e76bd66c6a43d

vel_cross_node velKernel 38 10 20001 0x92b21300c7ef2a40

vel_cross_node velKernel 38 11 20001 0x337ba302d94b9797

vel_cross_node velKernel 38 12 20001 0x4117737df33ad495

vel_cross_node velKernel 38 13 20001 0x66baedca5decffc0

vel_cross_node velKernel 38 14 20001 0xaac3bc0e965c38bd

vel_cross_node velKernel 38 15 20001 0x8b6ff1f6033fe776

end NavierStokes.Nonuniqueness.Shifted.Lower
