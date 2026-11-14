/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `0` to `7` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 18 0 20001 0x5c623348ac7fe6ae

vel_cross_node velKernel 18 1 20001 0x6a4be8c72a451991

vel_cross_node velKernel 18 2 20001 0xb20213e660b45287

vel_cross_node velKernel 18 3 20001 0x02587d3b108ffd8f

vel_cross_node velKernel 18 4 20001 0xb1b38252c3bbed37

vel_cross_node velKernel 18 5 20001 0x3f214e9b5763541d

vel_cross_node velKernel 18 6 20001 0xc550366e834bc4db

vel_cross_node velKernel 18 7 20001 0xb769ac5a5b896b8b

end NavierStokes.Nonuniqueness.Shifted.Lower
