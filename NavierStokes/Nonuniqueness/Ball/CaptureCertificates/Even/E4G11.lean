/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG1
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
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG1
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
# Gram rows `G1` `10` to `18`

One of the two shards of the same form, one range of rows per file. The check `evenE4G1Rows_eq_1` is
a computation that the kernel runs (`cega`). `evenCapture_eps4` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even residual Gram table evenE4G1 equals its exact packed product on global rows
`10 ≤ i < 19` within `Fin 19`, in 113-bit slots. The four tables are
`GE=Cᵀ diag(El) C`, `G1=Vᵀ diag(Ei) V`, `G2=Vᵀ diag(Ei*Eh) C`, and
`G3=Cᵀ diag(Ei*Eh^2) C`, using integer columns `C=Cnum*2^p` and decoded `V`. -/
theorem evenE4G1Rows_eq_1 : ∀ i : Fin 19, 10 ≤ i.val → i.val < 19 →
    evenE4G1Rows i.val = packedMatMulRow 113
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenE4Ei k * signedSlot 106 k.val (evenK6V.getNat i.val))
    (fun (k : Fin 1257) (j : Fin 19) ↦ signedSlot 106 k.val (evenK6V.getNat j.val)) i := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
