/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `26`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 26 0 20001 0xf5c890a70775da22

vel_cross_node velKernel 26 1 20001 0x2151930cce7b2e48

vel_cross_node velKernel 26 2 20001 0xb51d24ab7195d8ee

vel_cross_node velKernel 26 3 20001 0x090540f76a5a5728

vel_cross_node velKernel 26 4 20001 0x2d20b311fa671315

vel_cross_node velKernel 26 5 20001 0x5b12c4798bb33524

vel_cross_node velKernel 26 6 20001 0xd5b4e6858fb4131e

vel_cross_node velKernel 26 7 20001 0x32c7c541ae9bb950

vel_cross_node velKernel 26 8 20001 0xf4447f42199b0623

vel_cross_node velKernel 26 9 20001 0x715f90cb29ae7a66

vel_cross_node velKernel 26 10 20001 0xf32a170ba306a0ef

vel_cross_node velKernel 26 11 20001 0x88caa1cb3cda7e30

vel_cross_node velKernel 26 12 20001 0x26b67553a8c74b28

vel_cross_node velKernel 26 13 20001 0xb2f4cc67ad5aa5cc

vel_cross_node velKernel 26 14 20001 0x9ff006075bacc391

vel_cross_node velKernel 26 15 20001 0x1dce1d1ce5560cd5

end NavierStokes.Nonuniqueness.Shifted.Lower
