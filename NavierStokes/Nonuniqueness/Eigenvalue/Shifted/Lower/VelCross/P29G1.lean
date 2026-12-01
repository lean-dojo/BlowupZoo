/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `29`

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

vel_cross_node velKernel 29 24 20001 0xfffdaf106a784595

vel_cross_node velKernel 29 25 20001 0xe27e5d46bdff703b

vel_cross_node velKernel 29 26 20001 0x9a172af83fe0f85a

vel_cross_node velKernel 29 27 20001 0x795f0f91247a452a

vel_cross_node velKernel 29 28 20001 0xa72bdf5cf8502c94

vel_cross_node velKernel 29 29 20001 0x4fd4e47d50a3bd30

vel_cross_node velKernel 29 30 20001 0xdd090c14250ad245

vel_cross_node velKernel 29 31 20001 0x22469dc7a6b73bce

end NavierStokes.Nonuniqueness.Shifted.Lower
