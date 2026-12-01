/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `15` of panel `0`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 0 0 20001 0xb33e02d1d562d804

vel_cross_node velKernel 0 1 20001 0x2a04cb06ee0f0c52

vel_cross_node velKernel 0 2 20001 0xc022c2c357867891

vel_cross_node velKernel 0 3 20001 0x40a1aa28e9f9be6e

vel_cross_node velKernel 0 4 20001 0x2b96eeb847126a8b

vel_cross_node velKernel 0 5 20001 0x5f1d960c66a160d1

vel_cross_node velKernel 0 6 20001 0xd366764e29d7cd2e

vel_cross_node velKernel 0 7 20001 0x4981b0ab5f42bd5c

vel_cross_node velKernel 0 8 20001 0x9fd58e7672df7223

vel_cross_node velKernel 0 9 20001 0xda8ec4b711e19eb2

vel_cross_node velKernel 0 10 20001 0x07c40548486313e3

vel_cross_node velKernel 0 11 20001 0x30fb34eeb32c1287

vel_cross_node velKernel 0 12 20001 0x8ed1b5783b5edf1e

vel_cross_node velKernel 0 13 20001 0xe32092c0a4ec0cc7

vel_cross_node velKernel 0 14 20001 0xfbb255ce55875c7c

vel_cross_node velKernel 0 15 20001 0x84ff3156df3051b6

end NavierStokes.Nonuniqueness.Shifted.Lower
