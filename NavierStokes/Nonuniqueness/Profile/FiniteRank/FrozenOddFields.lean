/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Scaling
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddFields
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate

/-!
# The odd finite-rank fields of the determinant route

The stored odd fields `φ_j` are least-squares solutions of the linearized equation at the frozen
candidate with the right side `-√(4π) Q ψ̄_j`, for the approximate eigenfunctions `ψ̄_j`
normalized in Lebesgue measure (`Ball.oddApproximateEigenfunction`). The fields of the
determinant route are `F_j = -(4π)^(-1/2) φ_j`, velocity and pressure together, which have the
right side `Q ψ̄_j`: `frozenOddFields j = (-Ball.eigenvectorNormalization) • storedOddField j`. The
determinant fields are `φ⁰_j = μ_j^(-1/2) F_j` with the capture eigenvalues
`μ_j = Ball.oddCaptureEigenvalue j`, that is the weights `Eigenvalue.oddDualWeight` of the
coordinates. The fields have the scale of the frozen candidate, and their Cartesian velocity,
pressure and residuals are `-(4π)^(-1/2)` times those of the stored fields, so certificates
computed from the stored rational arrays apply to them.

## Implementation notes

Section 6.4 computes the fields of `v` for the operator `L_v - λ`, with the orthogonality constraint
`⟨φ^v_n, v⟩ = 0`. The determinant route has no approximate eigenfunction `v`, so our odd fields are
computed for the linearized operator itself, with no shift and no constraint.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 4.2.1: the fields `φ_j` of equation (4.13), in the sector of `v`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile

/-- The odd fields `F_j = -(4π)^(-1/2) φ_j` of the determinant route. -/
def frozenOddFields (j : Fin 25) : OddCoefficients 300 150 :=
  (-Ball.eigenvectorNormalization) • storedOddField j

/-- The odd fields have scale `22`. -/
theorem frozenOddFields_scale (j : Fin 25) : (frozenOddFields j).scale = 22 :=
  storedOddField_scale j

/-- The odd fields have the scale of the frozen candidate. -/
theorem frozenOddFields_scale_eq (j : Fin 25) :
    (frozenOddFields j).scale = frozenCandidate.scale := by
  rw [frozenOddFields_scale, frozenCandidate_scale]

/-- The velocity-pressure residual of an odd field at any base is `-(4π)^(-1/2)` times that of
the stored field. -/
theorem linearizedPressureResidual_frozenOddFields {N K : ℕ} (A : CandidateCoefficients N K)
    (eigenvalue pressureMultiplier : ℝ) (j : Fin 25) :
    (frozenOddFields j).linearizedPressureResidual A eigenvalue pressureMultiplier =
      (-Ball.eigenvectorNormalization) •
        (storedOddField j).linearizedPressureResidual A eigenvalue pressureMultiplier :=
  OddCoefficients.linearizedPressureResidual_smul _ _ A eigenvalue pressureMultiplier

end NavierStokes.Nonuniqueness.FiniteRank
