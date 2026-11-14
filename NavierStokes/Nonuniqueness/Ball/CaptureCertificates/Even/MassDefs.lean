/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The mass check of a even mode
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass check of mode `a` against its tabulated squared-norm bounds. -/
def evenCapMassOk (a : ℕ) : Bool :=
  massCheck (evenRadialMode a).kind (evenRadialMode a).degree (evenRadialMode a).numerator
    (evenCapMlo a) (evenCapMhi a)

end NavierStokes.Nonuniqueness.Ball
