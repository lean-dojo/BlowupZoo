/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 24 20001 0x7bf8383835a55c28

vel_cross_node velKernel 1 25 20001 0x4c267b138203e33d

vel_cross_node velKernel 1 26 20001 0x256a22be3c001216

vel_cross_node velKernel 1 27 20001 0x88848e940b393b4c

vel_cross_node velKernel 1 28 20001 0x756c16d34ccdacc5

vel_cross_node velKernel 1 29 20001 0xa2a5ae9af9b5b215

vel_cross_node velKernel 1 30 20001 0xe6ecaefa24f238ea

vel_cross_node velKernel 1 31 20001 0x1fca130bdb41fcd5

end NavierStokes.Nonuniqueness.Shifted.Upper
