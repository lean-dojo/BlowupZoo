/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks

/-!
# The product check of the even K₆ certificate, columns `13` to `18`
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- For even product columns `13 ≤ j < 19` within `Fin 19`, the packed
product residual passes the 67-bit signed guard in 106-bit slots. It combines
the rounded coefficient column with 1257 center rows and subtracts the scaled product. -/
theorem evenK6V_check_2 : ∀ j : Fin 19, 13 ≤ j.val → j.val < 19 →
    signedGuardCheck 106 67 1257 (productRow 106 1257 73786976294838206464
      (2 ^ (40 + 50 - 24)) evenCapA.getNat
      (roundedColumn evenK6Cnum (fun k ↦ evenCapP k) (96 + 3) 50 j)
      (evenK6V.getNat j.val)) = true := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
