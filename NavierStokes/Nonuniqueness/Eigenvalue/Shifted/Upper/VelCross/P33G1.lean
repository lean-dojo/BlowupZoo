/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 16 20001 0x4414de96c0c7f8a5

vel_cross_node velKernel 33 17 20001 0x28d353040f0dfe99

vel_cross_node velKernel 33 18 20001 0xd74c5df2d8dae35b

vel_cross_node velKernel 33 19 20001 0x69254709bc9b665b

vel_cross_node velKernel 33 20 20001 0x8ef695370853482e

vel_cross_node velKernel 33 21 20001 0x864cf768654d8bda

vel_cross_node velKernel 33 22 20001 0x98567ba5345872ac

vel_cross_node velKernel 33 23 20001 0xd2b175945aed8b3b

vel_cross_node velKernel 33 24 20001 0x01f31b8fc04030f1

vel_cross_node velKernel 33 25 20001 0x55447a10f0c58305

vel_cross_node velKernel 33 26 20001 0xe4670520e7648a73

vel_cross_node velKernel 33 27 20001 0xc150959797ae677d

vel_cross_node velKernel 33 28 20001 0x0e93b519e03d27df

vel_cross_node velKernel 33 29 20001 0xd55cfddc8b5c105e

vel_cross_node velKernel 33 30 20001 0x9e3b00cdffd1b66d

vel_cross_node velKernel 33 31 20001 0x1ed89aa782118585

end NavierStokes.Nonuniqueness.Shifted.Upper
