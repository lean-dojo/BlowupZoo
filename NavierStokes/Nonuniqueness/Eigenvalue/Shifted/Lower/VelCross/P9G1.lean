/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `9`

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

vel_cross_node velKernel 9 24 20001 0x5bdf211726003d63

vel_cross_node velKernel 9 25 20001 0x3bd0cc62a199ca60

vel_cross_node velKernel 9 26 20001 0xd8cc3d019c5c174a

vel_cross_node velKernel 9 27 20001 0x5b042b83b00352ab

vel_cross_node velKernel 9 28 20001 0x49d0d72cbc9be807

vel_cross_node velKernel 9 29 20001 0x32c58e732060d494

vel_cross_node velKernel 9 30 20001 0x7c8f394e51a25d8b

vel_cross_node velKernel 9 31 20001 0x28636f634881750d

end NavierStokes.Nonuniqueness.Shifted.Lower
