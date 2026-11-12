/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 8 20001 0x19df8f9dbd74f836

vel_cross_node velKernel 2 9 20001 0x111bf7a80f92e9a0

vel_cross_node velKernel 2 10 20001 0xe2801d62038cb4b7

vel_cross_node velKernel 2 11 20001 0xcd317fd422843b37

vel_cross_node velKernel 2 12 20001 0xff703f97be69ae11

vel_cross_node velKernel 2 13 20001 0x3c94633f68ad1eb5

vel_cross_node velKernel 2 14 20001 0x1d3ba712c4b92b93

vel_cross_node velKernel 2 15 20001 0x3d45172e48e72f1d

end NavierStokes.Nonuniqueness.Shifted.Upper
