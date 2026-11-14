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
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `23` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 18 16 20001 0x08ae1e02df208dfd

vel_cross_node velKernel 18 17 20001 0x3679d18804562547

vel_cross_node velKernel 18 18 20001 0x765b3d1558486b67

vel_cross_node velKernel 18 19 20001 0x698b367d214e518b

vel_cross_node velKernel 18 20 20001 0x9d38bc8e1039da7f

vel_cross_node velKernel 18 21 20001 0xfde34a98ab86853f

vel_cross_node velKernel 18 22 20001 0x236f32794b698829

vel_cross_node velKernel 18 23 20001 0xb71b19c317acb3d5

end NavierStokes.Nonuniqueness.Shifted.Upper
