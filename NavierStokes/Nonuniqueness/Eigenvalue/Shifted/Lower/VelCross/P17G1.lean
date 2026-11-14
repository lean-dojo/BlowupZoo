/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP17
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 8 20001 0x65cfd281017d4920

vel_cross_node velKernel 17 9 20001 0x5c574959ff742576

vel_cross_node velKernel 17 10 20001 0x340664ad74fb3db1

vel_cross_node velKernel 17 11 20001 0x53b2f5734356813d

vel_cross_node velKernel 17 12 20001 0x8f0a1b4b4e5a7f72

vel_cross_node velKernel 17 13 20001 0xbd041bb131f52f77

vel_cross_node velKernel 17 14 20001 0x027d6449fc37d3e2

vel_cross_node velKernel 17 15 20001 0x3c2053725cb9e7b5

end NavierStokes.Nonuniqueness.Shifted.Lower
