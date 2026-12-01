/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The product check of the odd K₆ certificate, columns `8` to `16`

One of the three shards of the same form, one range of columns per file. The check `oddK6V_check_1`
is a computation that the kernel runs (`cega`).
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3`,
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6` use it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For odd product columns `8 ≤ j < 17` within `Fin 25`, the packed
product residual passes the 67-bit signed guard in 109-bit slots. It combines
the rounded coefficient column with 1260 center rows and subtracts the scaled product. -/
theorem oddK6V_check_1 : ∀ j : Fin 25, 8 ≤ j.val → j.val < 17 →
    signedGuardCheck 109 67 1260 (productRow 109 1260 73786976294838206464
      (2 ^ (40 + 50 - 24)) oddCapA.getNat
      (roundedColumn oddK6Cnum (fun k ↦ oddCapP k) (96 + 0) 50 j)
      (oddK6V.getNat j.val)) = true := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
