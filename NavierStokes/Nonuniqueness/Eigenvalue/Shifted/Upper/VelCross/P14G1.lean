/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `14`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 14 16 20001 0xfcca5055f5daea56

vel_cross_node velKernel 14 17 20001 0xa27ee3659a57500f

vel_cross_node velKernel 14 18 20001 0xab901d12e203f4a6

vel_cross_node velKernel 14 19 20001 0x70dd8c815d294620

vel_cross_node velKernel 14 20 20001 0xc65ed77bb9bff923

vel_cross_node velKernel 14 21 20001 0x5884e2ac3551dda2

vel_cross_node velKernel 14 22 20001 0xe06af52af70a6061

vel_cross_node velKernel 14 23 20001 0x19a64f02e6356e3e

vel_cross_node velKernel 14 24 20001 0x3d6d335705e5828b

vel_cross_node velKernel 14 25 20001 0xf6785b82b2dbc807

vel_cross_node velKernel 14 26 20001 0x74943b3fb2c1a301

vel_cross_node velKernel 14 27 20001 0x44a66a82c5b651f4

vel_cross_node velKernel 14 28 20001 0xae873a8dd111cc98

vel_cross_node velKernel 14 29 20001 0x8426657625148101

vel_cross_node velKernel 14 30 20001 0xb3279d932efe4ac1

vel_cross_node velKernel 14 31 20001 0x950f147607460443

end NavierStokes.Nonuniqueness.Shifted.Upper
