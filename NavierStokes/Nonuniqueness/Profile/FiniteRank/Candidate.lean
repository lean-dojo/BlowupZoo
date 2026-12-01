/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Candidate
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialPhysical

/-!
# Exact continuum evaluation of decaying finite-rank fields

The even finite-rank fields of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.2 and
Remark 12) are stored in boundary index three of the pinned numerical source. Their angular
bases are those of the stationary profile: the radial velocity in even spherical modes through
the exact cosine conversion, the polar velocity in its negative derivative, the swirl in odd
angular sines and the pressure in even angular cosines. Every velocity radial family is the
even sine `sin((2m+2)β)` of descriptor `00`, which vanishes at both ends of `[0, π/2]`; the
pressure keeps the odd radial cosines. The polar coefficients are overwritten by the `00`
divergence stencil with the even spherical eigenvalue `(2l+2)(2l+3)`.

The even sine family is the branch of `Eigenpair.radialEvaluation` at every nonzero column
index; the index `Eigenpair.evenSineBranch` selects it here, so its derivative, bounds and tails
are shared with the eigenfunction. These are the exact-real counterparts of `div_mat` and
`calc_Utheta_divfree` in `src/My_Fourier.jl`, commit `615ee6f3eca3abad7b5814fe9334bcd80bea0328` of
`HouGroup2026/3d-navier-stokes-nonuniqueness`. The weighted compactified divergence of every
angular mode vanishes for every coefficient array (`evenSine_modal_divergence_eq_zero`); the
identification with a Cartesian field is in `FiniteRank/CartesianReconstruction`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Remark 12: the radial basis `sin(2mβ)` of the fields `φ_n^U` and the modified divergence-free
  condition.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open NavierStokes.SpectralProfile (evenAngularEigenvalue scalarAngularBasis polarAngularBasis
  radialDivergence oddSineMode hasDerivAt_angularFlux)
open NavierStokes.SpectralProfile.Eigenpair (radialEvaluation hasDerivAt_radialEvaluation
  radialModeDerivative divergenceCoefficients radialEvaluation_divergenceCoefficients
  physicalRadialMode physicalRadialMode_balance_eq evenSineMode evenSineBranch)
open scoped BigOperators

/-- The polar coefficients of boundary index three: the `00` stencil scaled by the negative
inverse even spherical eigenvalue. -/
def evenSinePolarCoefficients {M : ℕ} (c : Fin M → ℝ) (l : ℕ) : Fin (M + 1) → ℝ :=
  -(evenAngularEigenvalue l)⁻¹ • divergenceCoefficients evenSineBranch c

/-- Each overwritten polar mode cancels the compactified radial divergence exactly. -/
theorem evenSine_modal_divergence_eq_zero {M : ℕ} (c : Fin M → ℝ) (l : ℕ) (β : ℝ) :
    radialDivergence (fun t ↦ radialEvaluation M evenSineBranch t c) β +
      evenAngularEigenvalue l *
        radialEvaluation (M + 1) evenSineBranch β (evenSinePolarCoefficients c l) = 0 := by
  have hμ : evenAngularEigenvalue l ≠ 0 := by
    unfold evenAngularEigenvalue
    positivity
  rw [evenSinePolarCoefficients, map_smul, smul_eq_mul,
    radialEvaluation_divergenceCoefficients]
  field_simp
  ring

/-- The physical polar radial factor after the overwrite. -/
def physicalEvenSinePolarMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  physicalRadialMode scale evenSineBranch (evenSinePolarCoefficients c l) r

/-- The overwrite gives the physical radial balance `r F' + 2F + μG = 0`. -/
theorem physicalEvenSinePolarMode_balance {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) (l : ℕ)
    (r : ℝ) :
    r * deriv (physicalRadialMode scale evenSineBranch c) r +
        2 * physicalRadialMode scale evenSineBranch c r +
      evenAngularEigenvalue l * physicalEvenSinePolarMode scale c l r = 0 := by
  rw [show physicalEvenSinePolarMode scale c l r = Real.cos (Real.arctan (r / scale)) *
    radialEvaluation (M + 1) evenSineBranch (Real.arctan (r / scale))
      (evenSinePolarCoefficients c l) from rfl, physicalRadialMode_balance_eq]
  exact mul_eq_zero_of_right _ (evenSine_modal_divergence_eq_zero c l _)

/-- Finite input arrays of boundary index three, the source layout of the even finite-rank
fields. The stored polar array records the input but is overwritten during reconstruction. -/
structure DecayingCoefficients (M L : ℕ) where
  /-- Physical radius scale in `β = arctan(r / scale)`. -/
  scale : ℝ
  /-- Radial velocity in even radial sines and even spherical angular modes. -/
  radial : Fin M → Fin L → ℝ
  /-- Stored polar coefficients, with one additional radial mode. -/
  storedPolar : Fin (M + 1) → Fin L → ℝ
  /-- Swirl velocity in even radial sines and odd angular sines. -/
  swirl : Fin M → Fin L → ℝ
  /-- Pressure in odd radial cosines and even angular cosines. -/
  pressure : Fin M → Fin L → ℝ

namespace DecayingCoefficients

variable {M L : ℕ} (B : DecayingCoefficients M L)

/-- Apply the source's polar overwrite independently in each even angular mode. -/
def overwrittenPolar (m : Fin (M + 1)) (l : Fin L) : ℝ :=
  evenSinePolarCoefficients (fun k ↦ B.radial k l) l m

/-- The compactified radial component with its explicit angular evaluation conversion. -/
def radialComponent (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, radialEvaluation M evenSineBranch β (fun m ↦ B.radial m l) * scalarAngularBasis L l θ

/-- The compactified polar component after the coefficient overwrite. -/
def polarComponent (β θ : ℝ) : ℝ :=
  ∑ l : Fin L, radialEvaluation (M + 1) evenSineBranch β (fun m ↦ B.overwrittenPolar m l) *
    polarAngularBasis L l θ

/-- The compactified swirl component in even radial sines and odd angular sines. -/
def swirlComponent (β θ : ℝ) : ℝ :=
  ∑ m, ∑ l : Fin L, B.swirl m l * evenSineMode m β * oddSineMode l θ

/-- Physical spherical velocity components, ordered radial, polar and azimuthal. -/
def sphericalVelocity (r θ : ℝ) : Fin 3 → ℝ :=
  let β := Real.arctan (r / B.scale)
  fun i ↦ Real.cos β *
    ![B.radialComponent β θ, B.polarComponent β θ, B.swirlComponent β θ] i

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
