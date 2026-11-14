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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `2`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 2 8 20001 0x346a78d15cedeb81

vel_cross_node velKernel 2 9 20001 0xb22e32c3a5db8453

vel_cross_node velKernel 2 10 20001 0x68a4fcee4880e527

vel_cross_node velKernel 2 11 20001 0x2ee434c26cc16691

vel_cross_node velKernel 2 12 20001 0xa6e35419d64df517

vel_cross_node velKernel 2 13 20001 0x316f7b59ee4602f4

vel_cross_node velKernel 2 14 20001 0xf4dd0662e167d7a4

vel_cross_node velKernel 2 15 20001 0x2ce9bbadadc486e7

end NavierStokes.Nonuniqueness.Shifted.Lower
