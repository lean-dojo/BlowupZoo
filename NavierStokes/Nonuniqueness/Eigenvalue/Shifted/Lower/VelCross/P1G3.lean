/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `1`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 1 24 20001 0x7967ca16bb9b9e9d

vel_cross_node velKernel 1 25 20001 0x2e8548df75fa48f7

vel_cross_node velKernel 1 26 20001 0x7a296fd04f737eb6

vel_cross_node velKernel 1 27 20001 0x5a790834ea849b10

vel_cross_node velKernel 1 28 20001 0x165172e2aba3af53

vel_cross_node velKernel 1 29 20001 0x8e188caf68f2b80f

vel_cross_node velKernel 1 30 20001 0xa9ff0bbaf91575b4

vel_cross_node velKernel 1 31 20001 0x48a9d5b8b1957961

end NavierStokes.Nonuniqueness.Shifted.Lower
