/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `12`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 12 8 20001 0xce41148a4df39023

vel_cross_node velKernel 12 9 20001 0x56daf1e673fe5ceb

vel_cross_node velKernel 12 10 20001 0x9d85092462b10b84

vel_cross_node velKernel 12 11 20001 0x32a93d86592520c6

vel_cross_node velKernel 12 12 20001 0xaa3b4fffdd635221

vel_cross_node velKernel 12 13 20001 0x4a4b1e0f421679cc

vel_cross_node velKernel 12 14 20001 0x17dbce4594ddc9e7

vel_cross_node velKernel 12 15 20001 0xe0dac92d77f87221

end NavierStokes.Nonuniqueness.Shifted.Upper
