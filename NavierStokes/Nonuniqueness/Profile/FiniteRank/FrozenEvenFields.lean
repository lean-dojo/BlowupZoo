/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Scaling
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenFields
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate

/-!
# The even finite-rank fields of the profile correction

The stored even fields `φ_j` are least-squares solutions of the linearized equation at the frozen
candidate with the right side `-√(4π) Q ψ̄_j`, for the approximate eigenfunctions `ψ̄_j`
normalized in Lebesgue measure (`Ball.evenApproximateEigenfunction`), with the pressure in the
sign of Assumption 1; the stored pressure arrays hold its negative (`PressureConvention`), and
`paperEvenField j` is the stored field with its pressure negated. The fields of the profile
correction are `F_j = -(4π)^(-1/2) φ_j`, velocity and pressure together, which have the right side
`Q ψ̄_j`:
`frozenEvenFields j = (-Ball.eigenvectorNormalization) • paperEvenField j`. They have the scale of
the frozen candidate, their Cartesian velocity and linearized residual are `-(4π)^(-1/2)` times
those of the stored fields and their pressure is `(4π)^(-1/2)` times the stored one, so
certificates computed from the stored rational arrays apply to them.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Section 4.2.1: the fields `φ_j` of equation (4.13), in the sector of `U`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile

/-- The stored even field `j` with its pressure negated, the pressure in the sign of
Assumption 1. -/
def paperEvenField (j : Fin 19) : DecayingCoefficients 300 150 :=
  { storedEvenField j with pressure := -(storedEvenField j).pressure }

/-- The paper field has the velocity of the stored field. -/
theorem cartesianVelocity_paperEvenField (j : Fin 19) :
    (paperEvenField j).cartesianVelocity = (storedEvenField j).cartesianVelocity :=
  rfl

/-- The even fields `F_j = -(4π)^(-1/2) φ_j` of the profile correction, with the paper's
pressure. -/
def frozenEvenFields (j : Fin 19) : DecayingCoefficients 300 150 :=
  (-Ball.eigenvectorNormalization) • paperEvenField j

/-- The even fields have scale `22`. -/
theorem frozenEvenFields_scale (j : Fin 19) : (frozenEvenFields j).scale = 22 :=
  storedEvenField_scale j

/-- The even fields have positive scale. -/
theorem frozenEvenFields_scale_pos (j : Fin 19) : 0 < (frozenEvenFields j).scale := by
  rw [frozenEvenFields_scale]
  norm_num

/-- The velocity of an even field is `-(4π)^(-1/2)` times that of the stored field. -/
theorem cartesianVelocity_frozenEvenFields (j : Fin 19) :
    (frozenEvenFields j).cartesianVelocity =
      (-Ball.eigenvectorNormalization) • (storedEvenField j).cartesianVelocity :=
  (DecayingCoefficients.cartesianVelocity_smul _ _).trans
    (by rw [cartesianVelocity_paperEvenField])

end NavierStokes.Nonuniqueness.FiniteRank
