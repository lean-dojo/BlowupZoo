/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 18 16 20001 0xe644d74a6c922d46

vel_cross_node velKernel 18 17 20001 0x8166cfe3dd299b06

vel_cross_node velKernel 18 18 20001 0xa19bd30bfbf00053

vel_cross_node velKernel 18 19 20001 0xe539f1ca0b5d17f8

vel_cross_node velKernel 18 20 20001 0xad4c9e4449cf8118

vel_cross_node velKernel 18 21 20001 0x3d23effcbd7a6c02

vel_cross_node velKernel 18 22 20001 0x7e891751fd32c5f6

vel_cross_node velKernel 18 23 20001 0xc10c1b87655bbf57

end NavierStokes.Nonuniqueness.Shifted.Lower
