/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 8 20001 0xca4520704cb67a71

vel_cross_node velKernel 37 9 20001 0x5e556afffaf5cf37

vel_cross_node velKernel 37 10 20001 0x5f4133e9005aa9f2

vel_cross_node velKernel 37 11 20001 0xce8f1eadbbf503c7

vel_cross_node velKernel 37 12 20001 0x08d88bea573814b7

vel_cross_node velKernel 37 13 20001 0xa02cecffbff98322

vel_cross_node velKernel 37 14 20001 0x2caa3ad1ce1c1a09

vel_cross_node velKernel 37 15 20001 0xcb85075b5201726f

end NavierStokes.Nonuniqueness.Shifted.Lower
