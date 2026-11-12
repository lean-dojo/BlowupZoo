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
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 24 20001 0x60eb8641395061ad

vel_cross_node velKernel 33 25 20001 0x0ded4b9a0280a853

vel_cross_node velKernel 33 26 20001 0x8dafa453bc268e61

vel_cross_node velKernel 33 27 20001 0x2c110f9f1aa57f1b

vel_cross_node velKernel 33 28 20001 0x507f353cd908dc12

vel_cross_node velKernel 33 29 20001 0x8367a62961666d13

vel_cross_node velKernel 33 30 20001 0xd589d040e332062b

vel_cross_node velKernel 33 31 20001 0x58da6eb8ef7093dc

end NavierStokes.Nonuniqueness.Shifted.Lower
