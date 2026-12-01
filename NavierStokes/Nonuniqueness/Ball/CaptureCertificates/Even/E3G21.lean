/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3Data
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3Data
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.EvenEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots
public meta import CAS.Numerics.CompactRows
public meta import CAS.Numerics.Binary64

/-!
# Gram rows `2` `10` to `18` of the even ε₃ certificate

One of the two shards of the same form, one range of rows per file. The check `evenE3G2Rows_eq_1` is
a computation that the kernel runs (`cega`). `evenCapture_eps3` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The even ε₃ Gram table G2 equals its exact packed matrix product on global rows
`10 ≤ i < 19` within `Fin 19`, with 279-bit slots. Table G1 is
`Cᵀ V`; table G2 is `Cᵀ diag(Dg + Td) C`, with integer columns `C = Cnum * 2^p`. -/
theorem evenE3G2Rows_eq_1 : ∀ i : Fin 19, 10 ≤ i.val → i.val < 19 →
    evenE3G2Rows i.val = packedMatMulRow 279
    (fun (i : Fin 19) (k : Fin 1257) ↦ evenK6Cnum k i * 2 ^ evenCapP k)
    (fun (k : Fin 1257) (j : Fin 19) ↦
      (((evenCapDg k + 356 : ℕ) : ℤ)) * (evenK6Cnum k j * 2 ^ evenCapP k)) i := by
  cega [fast, batch := 19]

end NavierStokes.Nonuniqueness.Ball
