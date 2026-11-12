/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 24 20001 0xba4b03ccfbb6cb15

vel_cross_node velKernel 17 25 20001 0x94c52fa686a9eba8

vel_cross_node velKernel 17 26 20001 0x1f7ada540add7ed3

vel_cross_node velKernel 17 27 20001 0xbcc87cd63b0b8da0

vel_cross_node velKernel 17 28 20001 0x104ba66da61b745b

vel_cross_node velKernel 17 29 20001 0x2e3615978296af76

vel_cross_node velKernel 17 30 20001 0x635311ab791d257b

vel_cross_node velKernel 17 31 20001 0xf5e37221aea14de9

end NavierStokes.Nonuniqueness.Shifted.Lower
