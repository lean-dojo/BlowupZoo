/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The product check of the even K₆ certificate, columns `0` to `5`

One of the three shards of the same form, one range of columns per file. The check `evenK6V_check_0`
is a computation that the kernel runs (`cega`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6` use it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For even product columns `0 ≤ j < 6` within `Fin 19`, the packed
product residual passes the 67-bit signed guard in 106-bit slots. It combines
the rounded coefficient column with 1257 center rows and subtracts the scaled product. -/
theorem evenK6V_check_0 : ∀ j : Fin 19, 0 ≤ j.val → j.val < 6 →
    signedGuardCheck 106 67 1257 (productRow 106 1257 73786976294838206464
      (2 ^ (40 + 50 - 24)) evenCapA.getNat
      (roundedColumn evenK6Cnum (fun k ↦ evenCapP k) (96 + 3) 50 j)
      (evenK6V.getNat j.val)) = true := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
