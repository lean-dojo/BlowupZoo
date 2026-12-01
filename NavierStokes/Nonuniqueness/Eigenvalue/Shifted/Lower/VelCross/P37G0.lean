/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP37
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `37`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 37 0 20001 0x5fe529f5e7eb1c5b

vel_cross_node velKernel 37 1 20001 0x6ada158eca396085

vel_cross_node velKernel 37 2 20001 0x9d19367a7ebd489a

vel_cross_node velKernel 37 3 20001 0x5169751e0c51af0f

vel_cross_node velKernel 37 4 20001 0x55a688b1ec96028d

vel_cross_node velKernel 37 5 20001 0x11bd55061fb93170

vel_cross_node velKernel 37 6 20001 0xb3906cbc13fd63e6

vel_cross_node velKernel 37 7 20001 0x87324b390295d424

vel_cross_node velKernel 37 8 20001 0xca4520704cb67a71

vel_cross_node velKernel 37 9 20001 0x5e556afffaf5cf37

vel_cross_node velKernel 37 10 20001 0x5f4133e9005aa9f2

vel_cross_node velKernel 37 11 20001 0xce8f1eadbbf503c7

vel_cross_node velKernel 37 12 20001 0x08d88bea573814b7

vel_cross_node velKernel 37 13 20001 0xa02cecffbff98322

vel_cross_node velKernel 37 14 20001 0x2caa3ad1ce1c1a09

vel_cross_node velKernel 37 15 20001 0xcb85075b5201726f

end NavierStokes.Nonuniqueness.Shifted.Lower
