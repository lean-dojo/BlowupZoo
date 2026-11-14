/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 8 20001 0x1f83a914ddc0b2ef

vel_cross_node velKernel 33 9 20001 0x9e2777def9e0d5ef

vel_cross_node velKernel 33 10 20001 0x266afdf2a5151485

vel_cross_node velKernel 33 11 20001 0xbb46c30fc635b393

vel_cross_node velKernel 33 12 20001 0x28ac98af6c7f6d98

vel_cross_node velKernel 33 13 20001 0x08524c988bb2475d

vel_cross_node velKernel 33 14 20001 0x616bdeffa1f45b7f

vel_cross_node velKernel 33 15 20001 0x1811f00ff4bb99e2

end NavierStokes.Nonuniqueness.Shifted.Lower
