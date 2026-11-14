/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `8`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 8 16 20001 0xaf1be9fbf7edf62e

vel_cross_node velKernel 8 17 20001 0x5f53761c1a069aca

vel_cross_node velKernel 8 18 20001 0x2f451f044b4ab662

vel_cross_node velKernel 8 19 20001 0xb34ae2084713b890

vel_cross_node velKernel 8 20 20001 0x6209ca1bcd920390

vel_cross_node velKernel 8 21 20001 0xa103e84942da9614

vel_cross_node velKernel 8 22 20001 0xaeac2c6006e201a3

vel_cross_node velKernel 8 23 20001 0xc9b181f1600e8e26

end NavierStokes.Nonuniqueness.Shifted.Lower
