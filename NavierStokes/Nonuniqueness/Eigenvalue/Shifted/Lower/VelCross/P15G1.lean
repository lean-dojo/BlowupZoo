/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `15`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 15 8 20001 0x27fa8671e134632f

vel_cross_node velKernel 15 9 20001 0xb686eabc91000254

vel_cross_node velKernel 15 10 20001 0x4a69985ae32ffb15

vel_cross_node velKernel 15 11 20001 0xb0481ab8c704d9be

vel_cross_node velKernel 15 12 20001 0xbf4c2f6b9bc14b40

vel_cross_node velKernel 15 13 20001 0xdbf9849349dbf489

vel_cross_node velKernel 15 14 20001 0xe76f967b6bb739c5

vel_cross_node velKernel 15 15 20001 0x8b3f670568bc8924

end NavierStokes.Nonuniqueness.Shifted.Lower
