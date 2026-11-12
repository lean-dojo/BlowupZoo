/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelKernel

/-!
# The cross kernel against the lower family's frozen velocities at nodes `16` to `23` of panel `33`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 33 16 20001 0x51060d052d202186

vel_cross_node velKernel 33 17 20001 0x7660b4bbf055bbf7

vel_cross_node velKernel 33 18 20001 0x6157a23d62ef2929

vel_cross_node velKernel 33 19 20001 0xc6a2e283be31131f

vel_cross_node velKernel 33 20 20001 0xdee60516e8856010

vel_cross_node velKernel 33 21 20001 0x935b971358c7e79f

vel_cross_node velKernel 33 22 20001 0x70f860ca3e8108be

vel_cross_node velKernel 33 23 20001 0x5cd7b096bd25009f

end NavierStokes.Nonuniqueness.Shifted.Lower
