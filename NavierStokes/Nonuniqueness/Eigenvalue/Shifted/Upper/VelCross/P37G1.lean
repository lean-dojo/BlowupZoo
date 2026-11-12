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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `8` to `15` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 8 20001 0xc4574d1f784d899b

vel_cross_node velKernel 37 9 20001 0x3105ab4ee94ff349

vel_cross_node velKernel 37 10 20001 0x4822ad4431fd8715

vel_cross_node velKernel 37 11 20001 0xbe58961aad425d53

vel_cross_node velKernel 37 12 20001 0xee514986def333fb

vel_cross_node velKernel 37 13 20001 0xa4b50393de2a4640

vel_cross_node velKernel 37 14 20001 0x0c31652e0c837b98

vel_cross_node velKernel 37 15 20001 0x42c52cb19b79da99

end NavierStokes.Nonuniqueness.Shifted.Upper
