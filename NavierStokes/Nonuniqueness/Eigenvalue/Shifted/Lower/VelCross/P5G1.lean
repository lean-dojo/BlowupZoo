/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP5
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `31` of panel `5`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 5 16 20001 0x91e6effc3854cf12

vel_cross_node velKernel 5 17 20001 0x5a81f74afd15d34e

vel_cross_node velKernel 5 18 20001 0x88f87368c5d27176

vel_cross_node velKernel 5 19 20001 0x6bfde9e0757e10eb

vel_cross_node velKernel 5 20 20001 0x54cfccafd33cafec

vel_cross_node velKernel 5 21 20001 0x906465856b116607

vel_cross_node velKernel 5 22 20001 0x494f1d99ba135363

vel_cross_node velKernel 5 23 20001 0x92fb0978b117cc61

vel_cross_node velKernel 5 24 20001 0x25fbb58b6324bd54

vel_cross_node velKernel 5 25 20001 0xec949b061e6e6c97

vel_cross_node velKernel 5 26 20001 0x48d218bebd486d44

vel_cross_node velKernel 5 27 20001 0x1bd7f45291a87f56

vel_cross_node velKernel 5 28 20001 0x637e2eab6a02b892

vel_cross_node velKernel 5 29 20001 0x887163dfdcf74995

vel_cross_node velKernel 5 30 20001 0x13a4ebe4d630046e

vel_cross_node velKernel 5 31 20001 0x803e3a3f4218ed45

end NavierStokes.Nonuniqueness.Shifted.Lower
