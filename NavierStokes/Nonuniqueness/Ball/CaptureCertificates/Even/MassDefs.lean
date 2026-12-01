/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The mass check of a even mode

Every even mode has a tabulated lower and upper bound for the squared norm of its basis function on
the ball `B(0, 32)`, on the grid `2⁻⁴⁰`. `evenCapMassOk` is the Boolean check of a mode `a`: an
enclosure of the squared norm, computed on the root interval of the mode, lies between
`evenCapMlo a` and `evenCapMhi a`. The 46 shards `Mass00` to `Mass45` evaluate it for the 1257
modes, and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.MassAll` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass check of mode `a` against its tabulated squared-norm bounds. -/
def evenCapMassOk (a : ℕ) : Bool :=
  massCheck (evenRadialMode a).kind (evenRadialMode a).degree (evenRadialMode a).numerator
    (evenCapMlo a) (evenCapMhi a)

end NavierStokes.Nonuniqueness.Ball
