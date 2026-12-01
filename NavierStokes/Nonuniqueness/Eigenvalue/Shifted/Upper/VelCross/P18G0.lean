/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The cross kernel against the upper family's frozen velocities at nodes `0` to `15` of panel `18`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (velBallStage velBallModes)
open NavierStokes.Nonuniqueness.Ball

vel_cross_node velKernel 18 0 20001 0x2b362188a9891f09

vel_cross_node velKernel 18 1 20001 0x05fd7995e4c93eb8

vel_cross_node velKernel 18 2 20001 0x1fad6c50aaf32570

vel_cross_node velKernel 18 3 20001 0xc080f3a44bd056ea

vel_cross_node velKernel 18 4 20001 0x1c1bebc9b304315a

vel_cross_node velKernel 18 5 20001 0xe02a0da81828f3fa

vel_cross_node velKernel 18 6 20001 0x3809c970fa5675d9

vel_cross_node velKernel 18 7 20001 0xc41ff3cd930a0918

vel_cross_node velKernel 18 8 20001 0x94375111023d681e

vel_cross_node velKernel 18 9 20001 0x6f8726d7ee50ee46

vel_cross_node velKernel 18 10 20001 0xdffe11a7c5f974c4

vel_cross_node velKernel 18 11 20001 0x55a903ad87bea3b9

vel_cross_node velKernel 18 12 20001 0x346109db9414812d

vel_cross_node velKernel 18 13 20001 0x5ee0954e4eb0e443

vel_cross_node velKernel 18 14 20001 0x272b842f8353c0bb

vel_cross_node velKernel 18 15 20001 0x74bb3a935afb2fb7

end NavierStokes.Nonuniqueness.Shifted.Upper
