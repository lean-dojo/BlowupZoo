/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP38
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `38`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 38 24 20001 0xf08b35c7da72d84e

vel_cross_node velKernel 38 25 20001 0x150dd00f5796dce3

vel_cross_node velKernel 38 26 20001 0x1f1ebad3dd6ef507

vel_cross_node velKernel 38 27 20001 0xeaf3f7f748d9f237

vel_cross_node velKernel 38 28 20001 0x03a1cde27889045e

vel_cross_node velKernel 38 29 20001 0x90e1036d77afaed4

vel_cross_node velKernel 38 30 20001 0x7f0da00e77640557

vel_cross_node velKernel 38 31 20001 0xaa2dad95f9fdd518

end NavierStokes.Nonuniqueness.Shifted.Upper
