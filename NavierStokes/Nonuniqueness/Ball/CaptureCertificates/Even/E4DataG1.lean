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
# The Gram rows `G1` of the even residual certificate

The table `G1` of the even residual certificate is the Gram matrix `Vᵀ diag(Ei) V` of the 19 product
columns `V`, weighted by the inverse energy weights `Ei` of the 1257 modes. `evenE4G1Lit` holds its
19 rows as one natural number, computed during elaboration by `computed_nat%` with entries in slots
of 113 bits, and `evenE4G1Rows` reads row `i`. The literal is data only: the shards `E4G10` and
`E4G11` prove that the rows are this product, and
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4Check` uses them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def evenE4G1Lit : ℕ := computed_nat% (packSlots (113 * 19) 19 fun i ↦
  if h : i < 19 then packedMatMulRow 113
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenE4Ei k * signedSlot 106 k.val (evenK6V.getNat i.val))
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def evenE4G1Rows (i : ℕ) : ℕ := slot (113 * 19) i evenE4G1Lit

end NavierStokes.Nonuniqueness.Ball
