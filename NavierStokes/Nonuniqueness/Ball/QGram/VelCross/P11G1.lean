/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP11

/-!
# The cross kernel against the frozen velocities at nodes `16` to `31` of panel `11`

The `vel_cross_node` commands of `VelCrossNodes`, written by `Computation/Ball/table-shards.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics
open NavierStokes.Nonuniqueness.Determinant (residualKernel velBallStage velBallModes)

vel_cross_node residualKernel 11 16 20001 0x102a9b7a32b340d8

vel_cross_node residualKernel 11 17 20001 0x25102be42fc33eac

vel_cross_node residualKernel 11 18 20001 0x593d2019fe3f9783

vel_cross_node residualKernel 11 19 20001 0x2b1d2964fe474caf

vel_cross_node residualKernel 11 20 20001 0x1664c78dcc627f08

vel_cross_node residualKernel 11 21 20001 0x049745f9839d3862

vel_cross_node residualKernel 11 22 20001 0x23c22dcb0b2dcc81

vel_cross_node residualKernel 11 23 20001 0xda7df7b61f80dd9a

vel_cross_node residualKernel 11 24 20001 0x79cca8c7bbedf6b2

vel_cross_node residualKernel 11 25 20001 0xfd8fdbb9eaf9ed25

vel_cross_node residualKernel 11 26 20001 0xd74f6b269493818f

vel_cross_node residualKernel 11 27 20001 0x94109d4f6542c986

vel_cross_node residualKernel 11 28 20001 0xb12df9af563f833e

vel_cross_node residualKernel 11 29 20001 0x34282572eab15e01

vel_cross_node residualKernel 11 30 20001 0xcfaa0c82cf5515d5

vel_cross_node residualKernel 11 31 20001 0xbf76346223a852c2

end NavierStokes.Nonuniqueness.Ball
