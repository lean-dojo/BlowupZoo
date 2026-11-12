/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP19
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `19`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 19 0 20001 0x6078c168e0ed4e89

vel_cross_node velKernel 19 1 20001 0x5f3e3a8455d70350

vel_cross_node velKernel 19 2 20001 0x4d86a39bdb04cf27

vel_cross_node velKernel 19 3 20001 0x02073d9fa4efda95

vel_cross_node velKernel 19 4 20001 0xf09b5ad2b658595d

vel_cross_node velKernel 19 5 20001 0x92648faca0ccc74d

vel_cross_node velKernel 19 6 20001 0x5787176304d46143

vel_cross_node velKernel 19 7 20001 0xc0afc5762b8fa8f0

end NavierStokes.Nonuniqueness.Shifted.Lower
