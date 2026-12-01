/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.CompensatedSimilarityForm
public import NavierStokes.Nonuniqueness.Correction.Certificates
public import NavierStokes.Nonuniqueness.Profile.CompensationMultiplier
public import PDE.Spaces.Sobolev.Calculus.LocalLipschitz

/-!
# The frozen candidate as a coefficient of the profile form

On a bounded open set `Ω ⊆ ℝ³` the frozen candidate `Ū` is a `W^{1,∞}` coefficient,
`frozenVelocityCoefficient hΩ hb`, whose first-order rows are its classical partial derivatives;
its weak divergence vanishes. With the `L∞` entries `publishedCompensation.cartesianMultiplier Ω`
of the compensation `Q`, a pointwise fluid compensation inequality
`⟨(∇Ū + Q) v, v⟩ ≥ -η ‖v‖²` off the origin gives the almost-everywhere matrix inequality required
by `similarityPrincipalForm_lower_bound` (`ae_frozenVelocityCoefficient_compensation`), hence the
coercivity `(1/4 - η) ‖u‖² + ‖∇u‖² ≤ ⟨L_Ū u + Q u, u⟩` on `H¹₀(Ω)` (HWY (4.5),
`frozen_similarityPrincipalForm_lower_bound`). The compensation term of the form is the integral
`∫ ⟨Q u, u⟩` over `Ω`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3). Section 4.1: the coercivity (4.5).
-/

@[expose] public noncomputable section

open MeasureTheory Metric SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev RealInnerProductSpace

namespace NavierStokes.Nonuniqueness

open SpectralProfile PDE

set_option linter.missingDocs true

variable {Ω : Set (ℝ^3)}

/-- The components of the frozen candidate are locally Lipschitz. -/
theorem locallyLipschitz_frozenCandidate_component (i : Fin 3) :
    LocallyLipschitz fun x ↦ frozenCandidate.cartesianVelocity x i := by
  -- Stated for an arbitrary field first: with the candidate in place, matching the composite with
  -- the component makes the kernel evaluate the candidate, which does not end when the bodies of
  -- Mathlib's definitions are visible.
  have key : ∀ f : ℝ^3 → ℝ^3, LocallyLipschitz f → LocallyLipschitz fun x ↦ f x i :=
    fun f hf ↦ (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).lipschitzWith.locallyLipschitz.comp hf
  exact key _ frozenCandidate.locallyLipschitz_cartesianVelocity

/-- The frozen candidate as `W^{1,∞}` coefficients on a bounded open set, with base rows its
components and first-order rows their classical partial derivatives. -/
def frozenVelocityCoefficient (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin 3) :
    W^{1,∞}(Ω) :=
  Classical.choose (exists_sobolev_rows_of_locallyLipschitz (p := ∞)
    (locallyLipschitz_frozenCandidate_component i) hΩ hb)

/-- The rows of the coefficient are the components and their classical partial derivatives. -/
theorem frozenVelocityCoefficient_rows (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (i : Fin 3)
    (a : DerivIndex 3 1) :
    ((frozenVelocityCoefficient hΩ hb i).val a : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω]
      firstOrderRows (fun x ↦ frozenCandidate.cartesianVelocity x i)
        (fun j ↦ PDE.partialDeriv j fun x ↦ frozenCandidate.cartesianVelocity x i) a :=
  Classical.choose_spec (exists_sobolev_rows_of_locallyLipschitz (p := ∞)
    (locallyLipschitz_frozenCandidate_component i) hΩ hb) a

/-- The base row of the coefficient is the component of the frozen candidate. -/
theorem frozenVelocityCoefficient_base_ae (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (i : Fin 3) :
    ((frozenVelocityCoefficient hΩ hb i : WkpAmbientOn 3 1 ∞ Ω) (baseIndex 3 1) :
      ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω]
        fun x ↦ frozenCandidate.cartesianVelocity x i := by
  simpa only [firstOrderRows_baseIndex] using frozenVelocityCoefficient_rows hΩ hb i (baseIndex 3 1)

/-- The first-order rows of the coefficient are the classical partial derivatives. -/
theorem frozenVelocityCoefficient_deriv_ae (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (i j : Fin 3) :
    ((frozenVelocityCoefficient hΩ hb i : WkpAmbientOn 3 1 ∞ Ω)
      (singleDerivIndex 3 j) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3 Ω]
        PDE.partialDeriv j fun x ↦ frozenCandidate.cartesianVelocity x i := by
  simpa only [firstOrderRows_singleDerivIndex] using
    frozenVelocityCoefficient_rows hΩ hb i (singleDerivIndex 3 j)

/-- Off the origin the partial derivatives of the components are the entries of the
derivative of the frozen candidate. -/
theorem partialDeriv_frozenCandidate_component {x : ℝ^3} (hx : x ≠ 0) (i j : Fin 3) :
    PDE.partialDeriv j (fun y ↦ frozenCandidate.cartesianVelocity y i) x =
      fderiv ℝ frozenCandidate.cartesianVelocity x (EuclideanSpace.single j 1) i :=
  (partialDeriv_apply j i (frozenCandidate.differentiableAt_cartesianVelocity hx)).symm

/-- The coefficient is weakly divergence free. -/
theorem sum_frozenVelocityCoefficient_deriv (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    ∑ i, (frozenVelocityCoefficient hΩ hb i : WkpAmbientOn 3 1 ∞ Ω)
      (singleDerivIndex 3 i) = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦
      (frozenVelocityCoefficient hΩ hb i : WkpAmbientOn 3 1 ∞ Ω)
        (singleDerivIndex 3 i)),
    ae_all_iff.mpr fun i ↦ frozenVelocityCoefficient_deriv_ae hΩ hb i i,
    ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3)),
    Lp.coeFn_zero ℝ ∞ (domainMeasure 3 Ω)] with x hsum hd hx hz
  rw [hsum, hz]
  simp only [hd]
  change PDE.divergence frozenCandidate.cartesianVelocity x = 0
  exact frozenCandidate.divergence_cartesianVelocity hx

/-- A pointwise fluid compensation inequality off the origin gives the almost-everywhere matrix
inequality for the derivative rows of the coefficient plus the compensation. -/
theorem ae_frozenVelocityCoefficient_compensation (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {η : ℝ}
    (hcomp : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -η * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫) :
    ∀ᵐ x ∂domainMeasure 3 Ω, ∀ w : Fin 3 → ℝ,
      -η * ∑ k, w k ^ 2 ≤ ∑ k, ∑ j,
        ((frozenVelocityCoefficient hΩ hb k : WkpAmbientOn 3 1 ∞ Ω)
          (singleDerivIndex 3 j) + publishedCompensation.cartesianMultiplier Ω k j)
            x * w j * w k := by
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      frozenVelocityCoefficient_deriv_ae hΩ hb k j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      publishedCompensation.cartesianMultiplier_ae Ω k j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ Lp.coeFn_add
      ((frozenVelocityCoefficient hΩ hb k : WkpAmbientOn 3 1 ∞ Ω)
        (singleDerivIndex 3 j)) (publishedCompensation.cartesianMultiplier Ω k j),
    ae_restrict_of_ae (volume.ae_ne (0 : ℝ^3))] with x hd hq hadd hx
  intro w
  let v : ℝ^3 := WithLp.toLp 2 w
  let A : ℝ^3 →L[ℝ] ℝ^3 :=
    fderiv ℝ frozenCandidate.cartesianVelocity x + publishedCompensation.cartesianOperator x
  have hentry (k j : Fin 3) :
      ((frozenVelocityCoefficient hΩ hb k : WkpAmbientOn 3 1 ∞ Ω)
        (singleDerivIndex 3 j) + publishedCompensation.cartesianMultiplier Ω k j)
          x = A (EuclideanSpace.single j 1) k := by
    rw [hadd k j, Pi.add_apply, hd k j, hq k j, partialDeriv_frozenCandidate_component hx]
    rfl
  have hquad : ∑ k, ∑ j,
      ((frozenVelocityCoefficient hΩ hb k : WkpAmbientOn 3 1 ∞ Ω)
        (singleDerivIndex 3 j) + publishedCompensation.cartesianMultiplier Ω k j)
          x * w j * w k = ⟪A v, v⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [continuousLinearMap_apply_coordinate, Real.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hentry]
  have hnorm : ∑ k, w k ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hquad, hnorm]
  exact hcomp x hx v

/-- The coercivity `(1/4 - η) ‖u‖² + ‖∇u‖² ≤ ⟨L_Ū u + Q u, u⟩` of the compensated principal form
on the ball, from the fluid compensation inequality (HWY (4.5)). -/
theorem frozen_similarityPrincipalForm_lower_bound (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {η : ℝ}
    (hcomp : ∀ x : ℝ^3, x ≠ 0 → ∀ v : ℝ^3, -η * ‖v‖ ^ 2 ≤
      ⟪fderiv ℝ frozenCandidate.cartesianVelocity x v +
        publishedCompensation.cartesianOperator x v, v⟫)
    (U : H¹₀(Ω; ℝ^3)) :
    (1 / 4 - η) * ‖ZeroBoundaryVectorSpace.toLp U‖ ^ 2 +
      ‖ZeroBoundaryVectorSpace.gradient U‖ ^ 2 ≤
        similarityPrincipalForm hΩ hb (frozenVelocityCoefficient hΩ hb)
          (publishedCompensation.cartesianMultiplier Ω) U U := by
  have h := similarityPrincipalForm_lower_bound hΩ hb
    (frozenVelocityCoefficient hΩ hb) (publishedCompensation.cartesianMultiplier Ω)
    η (sum_frozenVelocityCoefficient_deriv hΩ hb)
    (ae_frozenVelocityCoefficient_compensation hΩ hb hcomp) U
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3] at h
  convert h using 2
  norm_num

/-- The pairing of the compensation multiplier on the ball is the integral of the compensation
pairing. -/
theorem sum_inner_cartesianMultiplier_smul (U V : H¹₀(Ω; ℝ^3)) :
    ∑ k, ∑ j, ⟪publishedCompensation.cartesianMultiplier Ω k j •
        baseCoordCLM (U j), baseCoordCLM (V k)⟫ =
      ∫ x in Ω, ⟪publishedCompensation.cartesianOperator x
        (ZeroBoundaryVectorSpace.toLp U x), ZeroBoundaryVectorSpace.toLp V x⟫ :=
  sum_inner_smul_baseCoordCLM_eq_integral _ publishedCompensation.cartesianOperator
    (publishedCompensation.cartesianMultiplier_ae _) U V

end NavierStokes.Nonuniqueness
