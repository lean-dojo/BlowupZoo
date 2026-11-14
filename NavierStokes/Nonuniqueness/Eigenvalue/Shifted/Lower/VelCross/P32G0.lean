/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP32
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `32`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 32 0 20001 0x935cc127199fdb6f

vel_cross_node velKernel 32 1 20001 0x08e855d05b7a77aa

vel_cross_node velKernel 32 2 20001 0x4a4ecc352448cb23

vel_cross_node velKernel 32 3 20001 0x65f4aa6a6649b463

vel_cross_node velKernel 32 4 20001 0x8e942ea9762ea3e5

vel_cross_node velKernel 32 5 20001 0x3766531b34473193

vel_cross_node velKernel 32 6 20001 0x724746d18864e9ab

vel_cross_node velKernel 32 7 20001 0xf065afb2b0feea07

end NavierStokes.Nonuniqueness.Shifted.Lower
