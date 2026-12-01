/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `17`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 17 0 20001 0xd73e37f400aae9bd

vel_cross_node velKernel 17 1 20001 0xda0451fd6a903582

vel_cross_node velKernel 17 2 20001 0x74cd5ee907c01a28

vel_cross_node velKernel 17 3 20001 0xe5d9844bf3958847

vel_cross_node velKernel 17 4 20001 0xbbef6f2fdc11638d

vel_cross_node velKernel 17 5 20001 0xed7511e0e5c1eef2

vel_cross_node velKernel 17 6 20001 0x7658971c8c6a0aa2

vel_cross_node velKernel 17 7 20001 0x5e8a51107fb0102b

vel_cross_node velKernel 17 8 20001 0x65cfd281017d4920

vel_cross_node velKernel 17 9 20001 0x5c574959ff742576

vel_cross_node velKernel 17 10 20001 0x340664ad74fb3db1

vel_cross_node velKernel 17 11 20001 0x53b2f5734356813d

vel_cross_node velKernel 17 12 20001 0x8f0a1b4b4e5a7f72

vel_cross_node velKernel 17 13 20001 0xbd041bb131f52f77

vel_cross_node velKernel 17 14 20001 0x027d6449fc37d3e2

vel_cross_node velKernel 17 15 20001 0x3c2053725cb9e7b5

end NavierStokes.Nonuniqueness.Shifted.Lower
