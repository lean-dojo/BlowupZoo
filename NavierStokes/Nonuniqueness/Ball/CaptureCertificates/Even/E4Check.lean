/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataGE
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG1
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG2
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG3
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
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataGE
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG1
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG2
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4DataG3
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
# The dense check of the even residual certificate

For the field `eps4` of `EvenCaptureCertificate`, one `19 × 19` integer matrix has to be positive
semidefinite. `evenE4_check` states that this matrix, built by `residualCertMatrix` from the four
Gram tables of the residual certificate, passes the dense LDLᵀ test `ldltCheck` at scale `2^1060`.
`evenE4_inv` and `evenE4_bounds` add integer inequalities for the energy weights of the 1257 modes,
such as `2 ^ 80 ≤ evenE4Ei k * evenE4El k`. The kernel runs all three (`cega [fast]`, the last two
in batches of 128 modes), and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Even.E4` uses
them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

set_option maxHeartbeats 1000000 in
-- Dense integer-matrix checks at about 2120 bits exceed the default heartbeat limit.
/-- The even ε₄ matrix passes the dense LDLᵀ residual test at scale `2^1060` and shift
zero. It is the displayed integer combination of `Λ GE Λ`, the weighted residual
Gram matrix, and `Λ^2`, encoding ε=`3/200`, θ=`1/2`, and
margin `417863167/1000000000000000`; `Λ = diag(Lam)` uses numerator entries. -/
theorem evenE4_check : ∀ _i : Fin 1, ldltCheck (residualCertMatrix
    (fun i j ↦ signedSlot 287 j.val (evenE4GERows i.val))
    (residualGram (fun i j ↦ signedSlot 113 j.val (evenE4G1Rows i.val))
      (fun i j ↦ signedSlot 242 j.val (evenE4G2Rows i.val))
      (fun i j ↦ signedSlot 371 j.val (evenE4G3Rows i.val)) evenK6Lam
      (40 + (96 + 3) + 108 - 24)) evenK6Lam
    (3 ^ 2 * 2 * 1000000000000000 * 2 ^ (40 + 2 * (40 + (96 + 3) + 108)))
    (200 ^ 2 * (2 + 1) * 1000000000000000 * 2 ^ (2 * 108 + 40 + 2 * (96 + 3)))
    (200 ^ 2 * 2 * 417863167 * 2 ^ (40 + 2 * (96 + 3) + 40 +
      2 * (40 + (96 + 3) + 108))))
    evenE4Lf evenE4Df 1060 0 = true := by
  cega [fast]

/-- At all 1257 even modes, the lower-energy integer is positive and its product with
the inverse-energy integer is at least `2^80`. The inverse numerator is at
most `2198616419410`; these are grid inequalities before conversion to real reciprocals. -/
theorem evenE4_inv : ∀ k : Fin 1257, 0 < evenE4El k ∧ 2 ^ 80 ≤ evenE4Ei k * evenE4El k ∧
    evenE4Ei k ≤ 2198616419410 := by
  cega [fast, batch := 128]

/-- The lower-energy, inverse-energy, and approximate-energy integers at all 1257
even modes have absolute value at most `2^42`. These are the slot-fit bounds
for the packed residual Gram products. -/
theorem evenE4_bounds : ∀ k : Fin 1257, (evenE4El k).natAbs ≤ 2 ^ 42 ∧
    (evenE4Ei k).natAbs ≤ 2 ^ 42 ∧ (evenE4Eh k).natAbs ≤ 2 ^ 42 := by
  cega [fast, batch := 128]

end NavierStokes.Nonuniqueness.Ball
