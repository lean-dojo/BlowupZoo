/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP3
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `3`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 3 0 20001 0xcfd3125bf662ca35

vel_cross_node velKernel 3 1 20001 0x7414b8480bf9f36b

vel_cross_node velKernel 3 2 20001 0xf26c4f3dee25f5d9

vel_cross_node velKernel 3 3 20001 0x26d07b44364bfe6d

vel_cross_node velKernel 3 4 20001 0x1d45c533997351a4

vel_cross_node velKernel 3 5 20001 0x01e34c989b97bb21

vel_cross_node velKernel 3 6 20001 0x3ef6c8468abba896

vel_cross_node velKernel 3 7 20001 0xe1e98b0316a83516

end NavierStokes.Nonuniqueness.Shifted.Lower
