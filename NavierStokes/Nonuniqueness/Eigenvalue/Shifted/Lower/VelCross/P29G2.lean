/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 29 16 20001 0xf9b51dfddde040c0

vel_cross_node velKernel 29 17 20001 0x7140cf8a3bf66605

vel_cross_node velKernel 29 18 20001 0x721ec6c464de7424

vel_cross_node velKernel 29 19 20001 0x90950b20bb4bfbe1

vel_cross_node velKernel 29 20 20001 0x233809cf49d9be35

vel_cross_node velKernel 29 21 20001 0x4030075ae933aaf1

vel_cross_node velKernel 29 22 20001 0xa4fa173b8e713a20

vel_cross_node velKernel 29 23 20001 0x3b5951fc29d26811

end NavierStokes.Nonuniqueness.Shifted.Lower
