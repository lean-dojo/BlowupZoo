/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataGE
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG1
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG2
public import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG3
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
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataGE
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG1
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG2
public meta import NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4DataG3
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
# The dense check of the odd residual certificate

For the field `eps4` of `OddCaptureCertificate`, one `25 × 25` integer matrix has to be positive
semidefinite. `oddE4_check` states that this matrix, built by `residualCertMatrix` from the four
Gram tables of the residual certificate, passes the dense LDLᵀ test `ldltCheck` at scale `2^1058`.
`oddE4_inv` and `oddE4_bounds` add integer inequalities for the energy weights of the 1260 modes,
such as `2 ^ 80 ≤ oddE4Ei k * oddE4El k`. The kernel runs all three (`cega [fast]`, the last two in
batches of 128 modes), and `NavierStokes.Nonuniqueness.Ball.CaptureCertificates.Odd.E4` uses them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

set_option maxHeartbeats 1000000 in
-- Dense integer-matrix checks at about 2116 bits exceed the default heartbeat limit.
/-- The odd ε₄ matrix passes the dense LDLᵀ residual test at scale `2^1058` and shift
zero. It is the displayed integer combination of `Λ GE Λ`, the weighted residual
Gram matrix, and `Λ^2`, encoding ε=`29/2000`, θ=`1/2`, and
margin `74555413/250000000000000`; `Λ = diag(Lam)` uses numerator entries. -/
theorem oddE4_check : ∀ _i : Fin 1, ldltCheck (residualCertMatrix
    (fun i j ↦ signedSlot 275 j.val (oddE4GERows i.val))
    (residualGram (fun i j ↦ signedSlot 117 j.val (oddE4G1Rows i.val))
      (fun i j ↦ signedSlot 238 j.val (oddE4G2Rows i.val))
      (fun i j ↦ signedSlot 359 j.val (oddE4G3Rows i.val)) oddK6Lam
      (40 + (96 + 0) + 108 - 24)) oddK6Lam
    (29 ^ 2 * 2 * 250000000000000 * 2 ^ (40 + 2 * (40 + (96 + 0) + 108)))
    (2000 ^ 2 * (2 + 1) * 250000000000000 * 2 ^ (2 * 108 + 40 + 2 * (96 + 0)))
    (2000 ^ 2 * 2 * 74555413 * 2 ^ (40 + 2 * (96 + 0) + 40 +
      2 * (40 + (96 + 0) + 108))))
    oddE4Lf oddE4Df 1058 0 = true := by
  cega [fast]

/-- At all 1260 odd modes, the lower-energy integer is positive and its product with
the inverse-energy integer is at least `2^80`. The inverse numerator is at
most `2188405194710`; these are grid inequalities before conversion to real reciprocals. -/
theorem oddE4_inv : ∀ k : Fin 1260, 0 < oddE4El k ∧ 2 ^ 80 ≤ oddE4Ei k * oddE4El k ∧
    oddE4Ei k ≤ 2188405194710 := by
  cega [fast, batch := 128]

/-- The lower-energy, inverse-energy, and approximate-energy integers at all 1260
odd modes have absolute value at most `2^42`. These are the slot-fit bounds
for the packed residual Gram products. -/
theorem oddE4_bounds : ∀ k : Fin 1260, (oddE4El k).natAbs ≤ 2 ^ 42 ∧
    (oddE4Ei k).natAbs ≤ 2 ^ 42 ∧ (oddE4Eh k).natAbs ≤ 2 ^ 42 := by
  cega [fast, batch := 128]

end NavierStokes.Nonuniqueness.Ball
