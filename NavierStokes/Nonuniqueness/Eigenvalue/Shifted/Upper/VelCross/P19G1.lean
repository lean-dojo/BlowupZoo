/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 8 20001 0x850e4fdfdaa2068b

vel_cross_node velKernel 19 9 20001 0xf3a6e3f9a0c28e4c

vel_cross_node velKernel 19 10 20001 0x21706be563c5450c

vel_cross_node velKernel 19 11 20001 0xf8bfab9b335b2f3c

vel_cross_node velKernel 19 12 20001 0xba52f0ce7f9d6829

vel_cross_node velKernel 19 13 20001 0x91c9509b8347a949

vel_cross_node velKernel 19 14 20001 0xa6597f4e003d723f

vel_cross_node velKernel 19 15 20001 0x73d4b820c0134040

end NavierStokes.Nonuniqueness.Shifted.Upper
