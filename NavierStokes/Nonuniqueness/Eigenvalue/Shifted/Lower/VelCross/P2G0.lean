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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 0 20001 0x91d6939013699e6d

vel_cross_node velKernel 2 1 20001 0xa7b3eab27b364500

vel_cross_node velKernel 2 2 20001 0x195764f9fc72bda5

vel_cross_node velKernel 2 3 20001 0xd619ebc69b260e50

vel_cross_node velKernel 2 4 20001 0xd803cd266b99e741

vel_cross_node velKernel 2 5 20001 0x744e78262dccc259

vel_cross_node velKernel 2 6 20001 0xfbccd783df3c84a8

vel_cross_node velKernel 2 7 20001 0xa71c88e282341954

end NavierStokes.Nonuniqueness.Shifted.Lower
