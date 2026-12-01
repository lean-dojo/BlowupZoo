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
# The dense check of the odd ε₃ certificate

For the field `eps3` of `OddCaptureCertificate`, one `25 × 25` integer matrix has to be positive
semidefinite. `oddE3_check` states that this matrix, built by `gramCertMatrix` from the Gram rows
`oddE3G1Rows` and `oddE3G2Rows` and the eigenvalue numerators `oddK6Lam`, passes the dense LDLᵀ test
`ldltCheck` at scale `2^422` with the stored factor `oddE3Lf` and diagonal `oddE3Df`. The kernel
runs the test (`cega [fast]`). `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E3` uses it
to prove the field.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

set_option maxHeartbeats 1000000 in
-- Dense integer-matrix checks at about 422 bits exceed the default heartbeat limit.
/-- The odd ε₃ matrix passes the dense LDLᵀ residual test at scale `2^422` and shift
zero. `gramCertMatrix` uses `A*(G+Gᵀ) - diag(B*Lam+C)`, with the displayed integer
factors encoding π upper bound `3141599968584/1000000000000` and margin `43285847/100000000000`. -/
theorem oddE3_check : ∀ _i : Fin 1, ldltCheck (gramCertMatrix
    (fun i j ↦ signedSlot 154 j.val (oddE3G1Rows i.val) * 2 ^ 112 -
      signedSlot 268 j.val (oddE3G2Rows i.val)) oddK6Lam
    (1000000000000 * 100000000000 * 2 ^ 108)
    (8 * 3141599968584 * 100000000000 * 2 ^ (2 * 96 + 40))
    (2 * 43285847 * 1000000000000 * 2 ^ (2 * 96 + 40 + 108)))
    oddE3Lf oddE3Df 422 0 = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
