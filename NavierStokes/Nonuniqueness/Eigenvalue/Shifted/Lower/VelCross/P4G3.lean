/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `24` to `31` of panel `4`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 4 24 20001 0x43682a444e86a798

vel_cross_node velKernel 4 25 20001 0x0f5f1a09fcc58820

vel_cross_node velKernel 4 26 20001 0x722e3b81d836746f

vel_cross_node velKernel 4 27 20001 0x4718878224d4fd18

vel_cross_node velKernel 4 28 20001 0x65a90384a4998f67

vel_cross_node velKernel 4 29 20001 0x30c48ee41d0d59c1

vel_cross_node velKernel 4 30 20001 0x351c4fec154b8959

vel_cross_node velKernel 4 31 20001 0x7eb6afe4dd50657e

end NavierStokes.Nonuniqueness.Shifted.Lower
