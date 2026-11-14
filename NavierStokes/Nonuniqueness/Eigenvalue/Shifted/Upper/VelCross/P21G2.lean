/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP21
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `21`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 21 16 20001 0xf745339ea99aba90

vel_cross_node velKernel 21 17 20001 0xf3c10ee7342737bc

vel_cross_node velKernel 21 18 20001 0xd7bc83cd2b79cf7b

vel_cross_node velKernel 21 19 20001 0x95951abcdee07a97

vel_cross_node velKernel 21 20 20001 0x90e46005596e3bc1

vel_cross_node velKernel 21 21 20001 0x4b0b37bafe3ea854

vel_cross_node velKernel 21 22 20001 0x2e2b9867bbcb31c9

vel_cross_node velKernel 21 23 20001 0x701ae07e060aa5b7

end NavierStokes.Nonuniqueness.Shifted.Upper
