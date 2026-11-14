/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 8 20001 0x6abf7de50317c655

vel_cross_node velKernel 17 9 20001 0x3596528130dd2592

vel_cross_node velKernel 17 10 20001 0xdc9ccfeef7dd6a2f

vel_cross_node velKernel 17 11 20001 0xe8570f686e067a31

vel_cross_node velKernel 17 12 20001 0xe87070864e0e4e05

vel_cross_node velKernel 17 13 20001 0xa47381038b69caf9

vel_cross_node velKernel 17 14 20001 0x897dfcce698370e5

vel_cross_node velKernel 17 15 20001 0xd91af4087d2a8e8a

end NavierStokes.Nonuniqueness.Shifted.Upper
