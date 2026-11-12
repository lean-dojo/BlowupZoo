/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP25
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `25`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 25 24 20001 0x726ac47cc871c3fb

vel_cross_node velKernel 25 25 20001 0xd4f697b2242ea905

vel_cross_node velKernel 25 26 20001 0xdc13332663dadb56

vel_cross_node velKernel 25 27 20001 0x04d19c43c7e50772

vel_cross_node velKernel 25 28 20001 0x2e0729dc019cd209

vel_cross_node velKernel 25 29 20001 0x68cda51921e8b865

vel_cross_node velKernel 25 30 20001 0xafe99ef0f247c396

vel_cross_node velKernel 25 31 20001 0x6ba4a58ad0852165

end NavierStokes.Nonuniqueness.Shifted.Lower
