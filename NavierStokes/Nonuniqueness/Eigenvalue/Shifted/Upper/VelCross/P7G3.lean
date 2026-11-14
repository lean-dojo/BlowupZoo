/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP7
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `7`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 7 24 20001 0x39541944b406a0d2

vel_cross_node velKernel 7 25 20001 0xebaf5baa9adc39fa

vel_cross_node velKernel 7 26 20001 0xc17d21233710996b

vel_cross_node velKernel 7 27 20001 0x9357f69c6e7eb500

vel_cross_node velKernel 7 28 20001 0xd3b16006c443656e

vel_cross_node velKernel 7 29 20001 0x19aabd132a46a3ae

vel_cross_node velKernel 7 30 20001 0x627787ad37782221

vel_cross_node velKernel 7 31 20001 0x6314db40f30d0a68

end NavierStokes.Nonuniqueness.Shifted.Upper
