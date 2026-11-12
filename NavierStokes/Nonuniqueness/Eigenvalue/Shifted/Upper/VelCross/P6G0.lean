/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 0 20001 0x10160ede089b8da8

vel_cross_node velKernel 6 1 20001 0x7fad0b8d314a7510

vel_cross_node velKernel 6 2 20001 0xca55ce222b6e2050

vel_cross_node velKernel 6 3 20001 0x17fe08d8c8543e99

vel_cross_node velKernel 6 4 20001 0xe7b19ad3d0cb1805

vel_cross_node velKernel 6 5 20001 0x3721727a8f29e077

vel_cross_node velKernel 6 6 20001 0x03775421744a5d9e

vel_cross_node velKernel 6 7 20001 0x0bda784696a7c50b

end NavierStokes.Nonuniqueness.Shifted.Upper
