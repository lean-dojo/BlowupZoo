/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Data
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.ResidualCertificateChecks
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Data
public meta import PDE.Numerics.Certificates.ResidualCertificateChecks
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots

/-!
# The Gram rows `G2` of the even residual certificate

The table `G2` of the even residual certificate is the matrix `Vᵀ diag(Ei Eh) C`, for the 19 product
columns `V`, the 19 coefficient columns `C`, the inverse energy weights `Ei` and the energy weights
`Eh` of the 1257 modes. `evenE4G2Lit` holds its rows as one natural number, computed during
elaboration by `computed_nat%` with entries in slots of 242 bits, and `evenE4G2Rows` reads row `i`.
The literal is data only: the shards `E4G20` and `E4G21` prove that the rows are this product, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Check` uses them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def evenE4G2Lit : ℕ := computed_nat% (packSlots (242 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 242
    (fun (i : Fin 19) (k : Fin 1257) ↦
      evenE4Ei k * evenE4Eh k * signedSlot 106 k.val (evenK6V.getNat i.val))
    (fun (k : Fin 1257) (j : Fin 19) ↦ evenK6Cnum k j * 2 ^ evenCapP k) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenE4G2Rows (i : ℕ) : ℕ := slot (242 * 19) i evenE4G2Lit

end NavierStokes.Nonuniqueness.Ball
