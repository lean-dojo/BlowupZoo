/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 0 20001 0x837d25ffa5e52d14

vel_cross_node velKernel 5 1 20001 0x8eec0b977b2f1255

vel_cross_node velKernel 5 2 20001 0x8df52905704aaff6

vel_cross_node velKernel 5 3 20001 0x614e33de8177ddd0

vel_cross_node velKernel 5 4 20001 0xb8ec7079d69ced83

vel_cross_node velKernel 5 5 20001 0x1c192b98d793fc94

vel_cross_node velKernel 5 6 20001 0x603d04892b843f5a

vel_cross_node velKernel 5 7 20001 0x9c1186efd215f0a8

end NavierStokes.Nonuniqueness.Shifted.Lower
