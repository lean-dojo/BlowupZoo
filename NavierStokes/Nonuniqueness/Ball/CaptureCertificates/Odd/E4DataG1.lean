/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The Gram rows `G1` of the odd residual certificate
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The Gram rows, computed during elaboration. -/
def oddE4G1Lit : ℕ := computed_nat% (packSlots (117 * 25) 25 fun i ↦
  if h : i < 25 then packedMatMulRow 117
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddE4Ei k * signedSlot 109 k.val (oddK6V.getNat i.val))
    (fun (k : Fin 1260) (j : Fin 25) ↦ signedSlot 109 k.val (oddK6V.getNat j.val)) ⟨i, h⟩
  else 0)

/-- Row `i` of the Gram rows. -/
def oddE4G1Rows (i : ℕ) : ℕ := slot (117 * 25) i oddE4G1Lit

end NavierStokes.Nonuniqueness.Ball
