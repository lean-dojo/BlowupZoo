/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3Data
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public import PDE.Numerics.Certificates.CaptureCertificateChecks
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public import CAS.Numerics.PackedLinearAlgebra
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3Data
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Params
public meta import PDE.Numerics.Certificates.CaptureCertificateChecks
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.Tables
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.A
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6U
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6V
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.K6Small
public meta import NavierStokes.Nonuniqueness.Ball.OddEigenvectorData
public meta import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.PackedSlots
public meta import CAS.Numerics.CompactRows
public meta import CAS.Numerics.Binary64

/-!
# Gram rows `2` `12` to `24` of the odd ε₃ certificate

One of the two shards of the same form, one range of rows per file. The check `oddE3G2Rows_eq_1` is
a computation that the kernel runs (`cega`). `oddCapture_eps3` in
`NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3` joins the shards.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd ε₃ Gram table G2 equals its exact packed matrix product on global rows
`12 ≤ i < 25` within `Fin 25`, with 268-bit slots. Table G1 is
`Cᵀ V`; table G2 is `Cᵀ diag(Dg + Td) C`, with integer columns `C = Cnum * 2^p`. -/
theorem oddE3G2Rows_eq_1 : ∀ i : Fin 25, 12 ≤ i.val → i.val < 25 →
    oddE3G2Rows i.val = packedMatMulRow 268
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddK6Cnum k i * 2 ^ oddCapP k)
    (fun (k : Fin 1260) (j : Fin 25) ↦
      (((oddCapDg k + 118 : ℕ) : ℤ)) * (oddK6Cnum k j * 2 ^ oddCapP k)) i := by
  cega [fast, batch := 25]

end NavierStokes.Nonuniqueness.Ball
