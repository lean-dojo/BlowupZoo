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
# The cross kernel against the lower family's frozen velocities at nodes `8` to `15` of panel `39`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 39 8 20001 0x190faaca7982537a

vel_cross_node velKernel 39 9 20001 0x88f3b1a50395f074

vel_cross_node velKernel 39 10 20001 0xc6a770546221b539

vel_cross_node velKernel 39 11 20001 0x615efdab2e114066

vel_cross_node velKernel 39 12 20001 0xf10fc735a535e4e2

vel_cross_node velKernel 39 13 20001 0x681484d903d2dacd

vel_cross_node velKernel 39 14 20001 0x1875e9f6edca5cfc

vel_cross_node velKernel 39 15 20001 0x9e2e535a08c78089

end NavierStokes.Nonuniqueness.Shifted.Lower
