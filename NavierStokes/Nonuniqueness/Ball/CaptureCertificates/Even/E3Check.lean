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
# The dense check of the even ε₃ certificate

For the field `eps3` of `EvenCaptureCertificate`, one `19 × 19` integer matrix has to be positive
semidefinite. `evenE3_check` states that this matrix, built by `gramCertMatrix` from the Gram rows
`evenE3G1Rows` and `evenE3G2Rows` and the eigenvalue numerators `evenK6Lam`, passes the dense LDLᵀ
test `ldltCheck` at scale `2^428` with the stored factor `evenE3Lf` and diagonal `evenE3Df`. The
kernel runs the test (`cega [fast]`). `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E3`
uses it to prove the field.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

set_option maxHeartbeats 1000000 in
-- Dense integer-matrix checks at about 428 bits exceed the default heartbeat limit.
/-- The even ε₃ matrix passes the dense LDLᵀ residual test at scale `2^428` and shift
zero. `gramCertMatrix` uses `A*(G+Gᵀ) - diag(B*Lam+C)`, with the displayed integer
factors encoding π upper bound `3141599968584/1000000000000` and margin `100721647/200000000000`. -/
theorem evenE3_check : ∀ _i : Fin 1, ldltCheck (gramCertMatrix
    (fun i j ↦ signedSlot 158 j.val (evenE3G1Rows i.val) * 2 ^ 115 -
      signedSlot 279 j.val (evenE3G2Rows i.val)) evenK6Lam
    (1000000000000 * 200000000000 * 2 ^ 108)
    (8 * 3141599968584 * 200000000000 * 2 ^ (2 * 99 + 40))
    (2 * 100721647 * 1000000000000 * 2 ^ (2 * 99 + 40 + 108)))
    evenE3Lf evenE3Df 428 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
