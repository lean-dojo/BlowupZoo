/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Stokes.Ball.TailBound
public import PDE.Fluid.Stokes.Ball.Orthogonality
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.Basis

/-!
# The basis functions of the ball as eigenvectors in the sector spaces

## Motivation

`TailBound` treats the modes of the ball as elements of the sector subspaces of `H¹(B(0, R))³`.
The computation of Hou, Wang and Yang works with the basis functions `besselBasis R k l α`
instead. Are they eigenvectors of the energy form in the same sense?

## The idea

A basis function is a constant times its mode, or `e_z`. The energy pairing and the `L²` pairing
are linear in the smooth field, so `energyPairing_mode` and `integral_norm_sq_mode_pos` carry
over with the constants. For a smooth field of the sector the
class in `H¹` has the field itself as its value almost everywhere, so inner products of classes
are integrals of the fields.

## Main results

All of them hold for every radius, sector, kind, degree and root in the stated ranges (scope:
all).

* `energyPairing_besselBasis`: `E(u, ψ) = ((α / R)² + η) ∫ ⟪u, ψ⟫` for divergence-free `u`.
* `integral_norm_sq_besselBasis_pos`: positive norm, away from `α² = l(l-1)(l+2)`.
* `inner_ballValueCLM_smoothSectorField`,
  `inner_ballValueCLM_smoothSectorField_smoothSectorField`: `L²` inner products with smooth
  sector fields as integrals.
* `sectorEnergyForm_smoothSectorField_besselBasis`: `E(f, Ψ) = ((α / R)² + η) ⟪f, Ψ⟫_{L²}` for
  the class `Ψ` of a basis function in the sector subspace.

## Relations

These restate `energyPairing_mode`, `energyPairing_zeroMode` and `integral_norm_sq_mode_pos` of
LeanPDE for `besselBasis`, through `besselBasis_eq_besselBasisScale_smul`. The orthogonality of
the basis functions in `L²` is `NavierStokes.Nonuniqueness.Ball.integral_inner_besselBasis_eq_zero`
of the nonuniqueness proof, from `mode_orthogonal`; it is not repeated here.
`NavierStokes.Nonuniqueness.Exact.Ball.evenSpectralData` and `oddSpectralData` use them to show
that level 8's trial fields form a spectral basis in the sense of the paper.

## What stays open

Nothing beyond the exception at `α² = l(l-1)(l+2)`, where the meridional basis function
vanishes.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 6.3, p. 63 ("Recall that
  `ψ^{s,i}_k` are orthogonal in `L²(Ω)` and `H¹(Ω)`").
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.CoordinateSystems SobolevSpace.GraphSpace
open PDE (partialDeriv divergence)
open scoped RealInnerProductSpace ContDiff Sobolev

namespace PDE.Fluid.Stokes.Ball

/-! ### Pairings of the basis functions -/

/-- On a divergence-free `u`, the energy pairing with a basis function at a root `α` is
`((α / R)² + η) ∫_B ⟪u, ψ⟫`; at the meridional root `α = 0` the basis function is `e_z`. -/
theorem energyPairing_besselBasis {R η : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ} {α : ℝ}
    (hα : boundaryFunction k l α = 0) (u : Fin 3 → H¹(Metric.ball (0 : ℝ^3) R))
    (hdiv : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : ℝ^3) R)),
      ∑ i, ∇ u x (finProdFinEquiv (i, i)) = 0) :
    energyPairing R η u (besselBasis R k l α) = ((α / R) ^ 2 + η) *
      ∫ x in Metric.ball (0 : ℝ^3) R, ⟪vectorWkpValueCLM u x, besselBasis R k l α x⟫ := by
  by_cases h : k = .azimuthal ∨ α ≠ 0
  · rw [besselBasis_eq_besselBasisScale_smul R h, energyPairing_smul,
      energyPairing_mode hR hα u hdiv]
    simp only [Pi.smul_apply, real_inner_smul_right, integral_const_mul]
    ring
  · obtain ⟨rfl, rfl⟩ : k = .meridional ∧ α = 0 := by
      cases k
      · exact ⟨rfl, by simpa using h⟩
      · exact absurd (Or.inl rfl) h
    rw [besselBasis_meridional_zero, energyPairing_zeroMode, zero_div, zero_pow two_ne_zero,
      zero_add]

/-- A basis function of degree `l ≥ 1` at `α > 0` has positive `L²` norm on the ball, unless it
is meridional with `α² = l(l-1)(l+2)`. -/
theorem integral_norm_sq_besselBasis_pos {R : ℝ} (hR : 0 < R) {k : ModeKind} {l : ℕ}
    (hl : 1 ≤ l) {α : ℝ} (hα : 0 < α) (hγ : k = .meridional → α ^ 2 ≠ l * (l - 1) * (l + 2)) :
    0 < ∫ x in Metric.ball (0 : ℝ^3) R, ‖besselBasis R k l α x‖ ^ 2 := by
  have hc : besselBasisScale R k l α ≠ 0 := by
    cases k with
    | meridional => exact besselBasisScale_meridional_ne_zero hR.ne' hl hα.ne' (hγ rfl)
    | azimuthal => exact (besselBasisScale_azimuthal_pos hR hα l).ne'
  rw [besselBasis_eq_besselBasisScale_smul R (Or.inr hα.ne')]
  simp only [Pi.smul_apply, norm_smul, mul_pow, integral_const_mul]
  exact mul_pos (by positivity) (integral_norm_sq_mode_pos hR k hl hα.ne')

/-! ### Smooth sector fields in `L²` -/

/-- The `L²(B(0, R))` value of a field of the sector: the map from the sector subspace of
`H¹(B(0, R))³` into `L²(B(0, R); ℝ³)`. -/
def sectorValue (R : ℝ) (odd : Bool) :
    sectorSubmodule R odd →L[ℝ] Lp (ℝ^3) 2 (volume.restrict (Metric.ball (0 : ℝ^3) R)) :=
  (ballValueCLM R).comp (sectorSubmodule R odd).subtypeL

/-- The `L²` value of a sector field is the value of the field. -/
theorem sectorValue_apply (R : ℝ) (odd : Bool) (u : sectorSubmodule R odd) :
    sectorValue R odd u = ballValueCLM R (u : BallH1Field R) :=
  rfl

/-- The energy form is the gradient form plus `η` times the `L²` inner product. -/
theorem sectorEnergyForm_eq_zero_add {R : ℝ} (η : ℝ) {odd : Bool} (u v : sectorSubmodule R odd) :
    sectorEnergyForm R η odd u v =
      sectorEnergyForm R 0 odd u v + η * ⟪sectorValue R odd u, sectorValue R odd v⟫ := by
  rw [sectorEnergyForm_apply, sectorEnergyForm_apply, sectorValue_apply, sectorValue_apply,
    zero_mul, add_zero]

/-- The `L²(B(0, R))` inner product of a sector field with a smooth sector field is the integral
against the smooth field. -/
theorem inner_ballValueCLM_smoothSectorField {R : ℝ} {odd : Bool} (f : sectorSubmodule R odd)
    {ψ : ℝ^3 → ℝ^3} (hψ : ContDiff ℝ ∞ ψ) (hdiv : ∀ x, divergence ψ x = 0)
    (heq : IsEquivariantUnderAxisRotation ψ)
    (hpar : ∀ x, ψ (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ x)) :
    ⟪ballValueCLM R (f : BallH1Field R),
        ballValueCLM R (smoothSectorField R odd hψ hdiv heq hpar : BallH1Field R)⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) R, ⟪vectorWkpValueCLM (ballFieldsCLM R f) x, ψ x⟫ := by
  rw [ballValueCLM_apply, ballValueCLM_apply, ballFieldsCLM_smoothSectorField, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vectorWkpValueCLM_smoothH1Field R hψ] with x hx
  rw [hx]

/-- The `L²(B(0, R))` inner product of two smooth sector fields is the integral of their
pointwise inner product. -/
theorem inner_ballValueCLM_smoothSectorField_smoothSectorField {R : ℝ} {odd : Bool}
    {ψ ψ' : ℝ^3 → ℝ^3} (hψ : ContDiff ℝ ∞ ψ) (hdiv : ∀ x, divergence ψ x = 0)
    (heq : IsEquivariantUnderAxisRotation ψ)
    (hpar : ∀ x, ψ (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ x))
    (hψ' : ContDiff ℝ ∞ ψ') (hdiv' : ∀ x, divergence ψ' x = 0)
    (heq' : IsEquivariantUnderAxisRotation ψ')
    (hpar' : ∀ x, ψ' (equatorialReflection x) = sectorSign odd • equatorialReflection (ψ' x)) :
    ⟪ballValueCLM R (smoothSectorField R odd hψ hdiv heq hpar : BallH1Field R),
        ballValueCLM R (smoothSectorField R odd hψ' hdiv' heq' hpar' : BallH1Field R)⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) R, ⟪ψ x, ψ' x⟫ := by
  rw [inner_ballValueCLM_smoothSectorField, ballFieldsCLM_smoothSectorField]
  refine integral_congr_ae ?_
  filter_upwards [vectorWkpValueCLM_smoothH1Field R hψ] with x hx
  rw [hx]

/-- **A basis function is an eigenvector of the energy form.** For a root `α` and a basis
function `ψ = besselBasis R k l α` of the parity of the sector, as an element `Ψ` of the sector
subspace, `E(f, Ψ) = ((α / R)² + η) ⟪f, Ψ⟫_{L²}` for every sector field `f`. -/
theorem sectorEnergyForm_smoothSectorField_besselBasis {R η : ℝ} (hR : 0 < R) {odd : Bool}
    {k : ModeKind} {l : ℕ} {α : ℝ} (hα : boundaryFunction k l α = 0)
    (hpar : ∀ x, besselBasis R k l α (equatorialReflection x) =
      sectorSign odd • equatorialReflection (besselBasis R k l α x))
    (f : sectorSubmodule R odd) :
    sectorEnergyForm R η odd f (smoothSectorField R odd (besselBasis_contDiff R k l α)
        (besselBasis_divergence_eq_zero R k l α)
        (besselBasis_isEquivariantUnderAxisRotation R k l α) hpar) =
      ((α / R) ^ 2 + η) * ⟪ballValueCLM R (f : BallH1Field R),
        ballValueCLM R (smoothSectorField R odd (besselBasis_contDiff R k l α)
          (besselBasis_divergence_eq_zero R k l α)
          (besselBasis_isEquivariantUnderAxisRotation R k l α) hpar : BallH1Field R)⟫ := by
  rw [sectorEnergyForm_smoothSectorField, inner_ballValueCLM_smoothSectorField,
    energyPairing_besselBasis hR hα _ (mem_sectorSubmodule_iff.mp f.2).1]

end PDE.Fluid.Stokes.Ball
