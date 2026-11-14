/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 8 20001 0xfda0f554ff5316fc

vel_cross_node velKernel 4 9 20001 0x9cab4b80f2050457

vel_cross_node velKernel 4 10 20001 0xebe9a49f667e837d

vel_cross_node velKernel 4 11 20001 0x89ea1185a001dec0

vel_cross_node velKernel 4 12 20001 0xe4a8b69796374813

vel_cross_node velKernel 4 13 20001 0xc505b12cd424d0b1

vel_cross_node velKernel 4 14 20001 0x2c9db840f759a7b9

vel_cross_node velKernel 4 15 20001 0xe28e39548163a7a1

end NavierStokes.Nonuniqueness.Shifted.Upper
