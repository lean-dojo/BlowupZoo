/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `35`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 35 0 20001 0x51c70ffc85f04d1d

vel_cross_node velKernel 35 1 20001 0x68f5e0d793c9913c

vel_cross_node velKernel 35 2 20001 0x1d8ff96edab0874e

vel_cross_node velKernel 35 3 20001 0xd1b50b696da67f20

vel_cross_node velKernel 35 4 20001 0xd18b52e88913f460

vel_cross_node velKernel 35 5 20001 0xcf67db2f6dd53468

vel_cross_node velKernel 35 6 20001 0x9d4bcaac330607b9

vel_cross_node velKernel 35 7 20001 0x1e17d24bc509f9c8

vel_cross_node velKernel 35 8 20001 0x54af04c639834627

vel_cross_node velKernel 35 9 20001 0x31841ee5fa99b917

vel_cross_node velKernel 35 10 20001 0xc884525ed9bd4b3d

vel_cross_node velKernel 35 11 20001 0xf2d5140196e005c3

vel_cross_node velKernel 35 12 20001 0x48754a264faad1b2

vel_cross_node velKernel 35 13 20001 0xfd9d89f5b0302b27

vel_cross_node velKernel 35 14 20001 0x016b6d3a21b9efaa

vel_cross_node velKernel 35 15 20001 0xaab1ea6133d0a074

end NavierStokes.Nonuniqueness.Shifted.Upper
