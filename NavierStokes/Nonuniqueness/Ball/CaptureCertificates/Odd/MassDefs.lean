/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The mass check of a odd mode

Every odd mode has a tabulated lower and upper bound for the squared norm of its basis function on
the ball `B(0, 32)`, on the grid `2⁻⁴⁰`. `oddCapMassOk` is the Boolean check of a mode `a`: an
enclosure of the squared norm, computed on the root interval of the mode, lies between `oddCapMlo a`
and `oddCapMhi a`. The 47 shards `Mass00` to `Mass46` evaluate it for the modes `1` to `1259`, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.MassAll` joins them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass check of mode `a` against its tabulated squared-norm bounds. -/
def oddCapMassOk (a : ℕ) : Bool :=
  massCheck (oddRadialMode a).kind (oddRadialMode a).degree (oddRadialMode a).numerator
    (oddCapMlo a) (oddCapMhi a)

end NavierStokes.Nonuniqueness.Ball
