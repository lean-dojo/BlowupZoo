/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureModeChecks
public import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The mass check of a odd mode
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The mass check of mode `a` against its tabulated squared-norm bounds. -/
def oddCapMassOk (a : ℕ) : Bool :=
  massCheck (oddRadialMode a).kind (oddRadialMode a).degree (oddRadialMode a).numerator
    (oddCapMlo a) (oddCapMhi a)

end NavierStokes.Nonuniqueness.Ball
