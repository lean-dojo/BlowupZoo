/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG2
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
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG2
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
# Gram rows `G2` `12` to `24`

One of the two shards of the same form, one range of rows per file. The check `oddE4G2Rows_eq_1` is
a computation that the kernel runs (`cega`). `oddCapture_eps4` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd residual Gram table oddE4G2 equals its exact packed product on global rows
`12 ≤ i < 25` within `Fin 25`, in 238-bit slots. The four tables are
`GE=Cᵀ diag(El) C`, `G1=Vᵀ diag(Ei) V`, `G2=Vᵀ diag(Ei*Eh) C`, and
`G3=Cᵀ diag(Ei*Eh^2) C`, using integer columns `C=Cnum*2^p` and decoded `V`. -/
theorem oddE4G2Rows_eq_1 : ∀ i : Fin 25, 12 ≤ i.val → i.val < 25 →
    oddE4G2Rows i.val = packedMatMulRow 238
    (fun (i : Fin 25) (k : Fin 1260) ↦
      oddE4Ei k * oddE4Eh k * signedSlot 109 k.val (oddK6V.getNat i.val))
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddK6Cnum k j * 2 ^ oddCapP k) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
