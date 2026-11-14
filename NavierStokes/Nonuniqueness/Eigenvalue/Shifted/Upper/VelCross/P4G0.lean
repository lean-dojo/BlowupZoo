/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `7` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 0 20001 0x4791fab3914df467

vel_cross_node velKernel 4 1 20001 0xaa674bcdbe22ad63

vel_cross_node velKernel 4 2 20001 0x6935b93fde266e92

vel_cross_node velKernel 4 3 20001 0xf086bc90e82c35f0

vel_cross_node velKernel 4 4 20001 0x2b9b3a9c7489cef4

vel_cross_node velKernel 4 5 20001 0x541f563c1ef92745

vel_cross_node velKernel 4 6 20001 0xfd3e1605fa2fb8b4

vel_cross_node velKernel 4 7 20001 0xef55fccd48779ee0

end NavierStokes.Nonuniqueness.Shifted.Upper
