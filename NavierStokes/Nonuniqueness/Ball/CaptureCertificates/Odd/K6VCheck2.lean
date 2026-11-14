/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The product check of the odd K₆ certificate, columns `17` to `24`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For odd product columns `17 ≤ j < 25` within `Fin 25`, the packed
product residual passes the 67-bit signed guard in 109-bit slots. It combines
the rounded coefficient column with 1260 center rows and subtracts the scaled product. -/
theorem oddK6V_check_2 : ∀ j : Fin 25, 17 ≤ j.val → j.val < 25 →
    signedGuardCheck 109 67 1260 (productRow 109 1260 73786976294838206464
      (2 ^ (40 + 50 - 24)) oddCapA.getNat
      (roundedColumn oddK6Cnum (fun k ↦ oddCapP k) (96 + 0) 50 j)
      (oddK6V.getNat j.val)) = true := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
