/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP29
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelKernel

/-!
# The cross kernel against the upper family's frozen velocities at nodes `16` to `31` of panel `29`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 29 16 20001 0xa2416de41b9dc801

vel_cross_node velKernel 29 17 20001 0xe269ba39332fb15b

vel_cross_node velKernel 29 18 20001 0x99c6079bdb2490db

vel_cross_node velKernel 29 19 20001 0x759f30eae19843fe

vel_cross_node velKernel 29 20 20001 0x9e3b33b3427a605b

vel_cross_node velKernel 29 21 20001 0xca40c12b04ea5b68

vel_cross_node velKernel 29 22 20001 0x01ec173fd0650bcb

vel_cross_node velKernel 29 23 20001 0x59eff63256045be1

vel_cross_node velKernel 29 24 20001 0x95c2ba6f0f951393

vel_cross_node velKernel 29 25 20001 0xc122c158e124d7e9

vel_cross_node velKernel 29 26 20001 0x3d8a26b1c173680b

vel_cross_node velKernel 29 27 20001 0x518bcf5ae99c3b03

vel_cross_node velKernel 29 28 20001 0xe5b0a762c7ba7256

vel_cross_node velKernel 29 29 20001 0x29d6694c902668eb

vel_cross_node velKernel 29 30 20001 0x2e99054c86658153

vel_cross_node velKernel 29 31 20001 0x5c434cc919cd288b

end NavierStokes.Nonuniqueness.Shifted.Upper
