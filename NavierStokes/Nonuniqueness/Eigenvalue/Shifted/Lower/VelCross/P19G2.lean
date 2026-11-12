/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 16 20001 0x715ada49e2a062b9

vel_cross_node velKernel 19 17 20001 0x7f37fda706a61dda

vel_cross_node velKernel 19 18 20001 0x9998ddc2ff5623d7

vel_cross_node velKernel 19 19 20001 0xb0d7c9d7e714c4c4

vel_cross_node velKernel 19 20 20001 0xabfc23f01fde3b47

vel_cross_node velKernel 19 21 20001 0xc23239ff9a7a4441

vel_cross_node velKernel 19 22 20001 0x271e25d62e021d50

vel_cross_node velKernel 19 23 20001 0xf87845bac1cb83ed

end NavierStokes.Nonuniqueness.Shifted.Lower
