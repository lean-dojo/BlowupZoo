/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP39
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 24 20001 0x7a3929e73db7d8ca

vel_cross_node velKernel 39 25 20001 0x64a3634f138caf76

vel_cross_node velKernel 39 26 20001 0x38bdd7a23bdb3ebb

vel_cross_node velKernel 39 27 20001 0x844c0ddf0403172d

vel_cross_node velKernel 39 28 20001 0x0291f1cc5295345f

vel_cross_node velKernel 39 29 20001 0x6ea74a60a83f0438

vel_cross_node velKernel 39 30 20001 0xe5bc56c43d33d7cf

vel_cross_node velKernel 39 31 20001 0x871ff3b24db656f7

end NavierStokes.Nonuniqueness.Shifted.Lower
