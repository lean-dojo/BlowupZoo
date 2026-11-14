/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `6`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 6 8 20001 0x34de6c02acff1616

vel_cross_node velKernel 6 9 20001 0x52281aac36df79f9

vel_cross_node velKernel 6 10 20001 0x5acb85786f6831c4

vel_cross_node velKernel 6 11 20001 0x1873d2e09a822f2f

vel_cross_node velKernel 6 12 20001 0x534da0f7aec4e60f

vel_cross_node velKernel 6 13 20001 0xf574bafdbbc0ab39

vel_cross_node velKernel 6 14 20001 0xd40b5bd681dbfda2

vel_cross_node velKernel 6 15 20001 0x713b5c766c2aa804

end NavierStokes.Nonuniqueness.Shifted.Upper
