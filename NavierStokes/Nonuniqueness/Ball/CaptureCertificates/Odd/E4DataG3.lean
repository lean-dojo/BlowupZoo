/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4Data
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.ResidualCertificateChecks
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4Data
public meta import PDE.Numerics.Certificates.ResidualCertificateChecks
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots

/-!
# The Gram rows `G3` of the odd residual certificate

The table `G3` of the odd residual certificate is the Gram matrix `Cᵀ diag(Ei Eh²) C` of the 25
coefficient columns `C`, weighted by the inverse energy weights `Ei` and the energy weights `Eh` of
the 1260 modes. `oddE4G3Lit` holds its rows as one natural number, computed during elaboration by
`computed_nat%` with entries in slots of 359 bits, and `oddE4G3Rows` reads row `i`. The literal is
data only: the shards `E4G30` and `E4G31` prove that the rows are this product, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4Check` uses them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def oddE4G3Lit : ℕ := computed_nat% (packSlots (359 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 359
    (fun (i : Fin 25) (k : Fin 1260) ↦
      oddE4Ei k * oddE4Eh k ^ 2 * (oddK6Cnum k i * 2 ^ oddCapP k))
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddE4G3Rows (i : ℕ) : ℕ := slot (359 * 25) i oddE4G3Lit

end NavierStokes.Nonuniqueness.Ball
