/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 16 20001 0x91e6effc3854cf12

vel_cross_node velKernel 5 17 20001 0x5a81f74afd15d34e

vel_cross_node velKernel 5 18 20001 0x88f87368c5d27176

vel_cross_node velKernel 5 19 20001 0x6bfde9e0757e10eb

vel_cross_node velKernel 5 20 20001 0x54cfccafd33cafec

vel_cross_node velKernel 5 21 20001 0x906465856b116607

vel_cross_node velKernel 5 22 20001 0x494f1d99ba135363

vel_cross_node velKernel 5 23 20001 0x92fb0978b117cc61

end NavierStokes.Nonuniqueness.Shifted.Lower
