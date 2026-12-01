/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP22
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `22`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 22 0 20001 0x711aa8e4d4c32b66

vel_cross_node velKernel 22 1 20001 0xaccc05065d998156

vel_cross_node velKernel 22 2 20001 0x9ad263be6a1a50ba

vel_cross_node velKernel 22 3 20001 0x56196b1b4c3caf58

vel_cross_node velKernel 22 4 20001 0x1f4c4483d20b2a09

vel_cross_node velKernel 22 5 20001 0x88260a33c7d8c2cb

vel_cross_node velKernel 22 6 20001 0x1e608d3efbac82d1

vel_cross_node velKernel 22 7 20001 0x359bd9c9dd4eec43

vel_cross_node velKernel 22 8 20001 0x9357d1efffd9fb17

vel_cross_node velKernel 22 9 20001 0xa4c0526cc9e5cbd5

vel_cross_node velKernel 22 10 20001 0x0989e59027cc0d24

vel_cross_node velKernel 22 11 20001 0xbcab776ed40be9b1

vel_cross_node velKernel 22 12 20001 0x20753c4a9dd0294f

vel_cross_node velKernel 22 13 20001 0x04fde8f935ae8f32

vel_cross_node velKernel 22 14 20001 0xf21bbc46442c95bf

vel_cross_node velKernel 22 15 20001 0x1f82d06ccc9506b6

end NavierStokes.Nonuniqueness.Shifted.Lower
