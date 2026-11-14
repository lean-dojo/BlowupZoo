/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP27
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `24` to `31` of panel `27`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 27 24 20001 0xbb3f6f109fac3cca

vel_cross_node velKernel 27 25 20001 0x1dbe84ba57126375

vel_cross_node velKernel 27 26 20001 0xba41674b6834b833

vel_cross_node velKernel 27 27 20001 0x7628fb33ca5171fb

vel_cross_node velKernel 27 28 20001 0xf9dabd146328c166

vel_cross_node velKernel 27 29 20001 0x2e42f73f629776b3

vel_cross_node velKernel 27 30 20001 0x5660f8001a9d9515

vel_cross_node velKernel 27 31 20001 0x82cf93f27ebe213d

end NavierStokes.Nonuniqueness.Shifted.Upper
