/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 0 20001 0x811ac097d4012ff5

vel_cross_node velKernel 21 1 20001 0x2a1d9eaa0f6054ad

vel_cross_node velKernel 21 2 20001 0xa145cb37ac1e8af3

vel_cross_node velKernel 21 3 20001 0xc850e347d0be11ee

vel_cross_node velKernel 21 4 20001 0x887f8f7283b77e19

vel_cross_node velKernel 21 5 20001 0x3f90b77751010796

vel_cross_node velKernel 21 6 20001 0xc23967543b5ad48b

vel_cross_node velKernel 21 7 20001 0xcf1dd631fd6618e7

end NavierStokes.Nonuniqueness.Shifted.Lower
