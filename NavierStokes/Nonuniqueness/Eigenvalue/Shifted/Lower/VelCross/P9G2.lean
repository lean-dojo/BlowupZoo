/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP9
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `9`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 9 16 20001 0x4b12c9078874572a

vel_cross_node velKernel 9 17 20001 0x87fe7fbfc8afd97e

vel_cross_node velKernel 9 18 20001 0x54730cff7a016008

vel_cross_node velKernel 9 19 20001 0x736e50b000ba427b

vel_cross_node velKernel 9 20 20001 0x3571646fee3f332c

vel_cross_node velKernel 9 21 20001 0x1103fa25c261da0e

vel_cross_node velKernel 9 22 20001 0x70f8ce427a03729e

vel_cross_node velKernel 9 23 20001 0x7fefca0da0abcf6f

end NavierStokes.Nonuniqueness.Shifted.Lower
