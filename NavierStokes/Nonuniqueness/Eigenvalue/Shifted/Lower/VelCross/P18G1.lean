/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `18`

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

vel_cross_node velKernel 18 24 20001 0x30fea8f7f4497ea6

vel_cross_node velKernel 18 25 20001 0xa6eb27b3d0c7e510

vel_cross_node velKernel 18 26 20001 0x50e35b95d16dc142

vel_cross_node velKernel 18 27 20001 0x6ac2927db943b1eb

vel_cross_node velKernel 18 28 20001 0xa4226e44d2958279

vel_cross_node velKernel 18 29 20001 0x14b53cc0b326b4b0

vel_cross_node velKernel 18 30 20001 0x8e50d192fdfc7c5a

vel_cross_node velKernel 18 31 20001 0x2a0f7400f6fb0a13

end NavierStokes.Nonuniqueness.Shifted.Lower
