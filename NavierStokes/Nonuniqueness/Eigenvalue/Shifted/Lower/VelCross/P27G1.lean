/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 8 20001 0xfb76b8e184221eb9

vel_cross_node velKernel 27 9 20001 0xc7a5346138580239

vel_cross_node velKernel 27 10 20001 0xf0bb8501f3b44bb6

vel_cross_node velKernel 27 11 20001 0xb8f483362cee2d35

vel_cross_node velKernel 27 12 20001 0x94951e79d6d5addc

vel_cross_node velKernel 27 13 20001 0x5dd93d5fbf43f3b7

vel_cross_node velKernel 27 14 20001 0x42ce9019f1d27110

vel_cross_node velKernel 27 15 20001 0xc9de6d0e6feb4495

end NavierStokes.Nonuniqueness.Shifted.Lower
