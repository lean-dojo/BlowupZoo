/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

import Euler.Mean.Solenoidal.WeakCurl
public import Euler.Analysis.Cylinder.Graph.Potential.CanonicalPotential
public import Euler.Mean.Coefficients.Multipliers
import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Euler.Mean.Reconstruction.SmoothRepresentative

/-!
# Classical constraints for the mean inverse

The mean inverse of §3.3 produces `B = F z_t` and the pressure gradient `dq̄ = f - B_t - MB` of
(3.26) as L² classes. Here the smooth representatives of these classes are shown to satisfy the
constraints of (3.19) pointwise. A smooth field in the closed gradient space is the gradient of
a scalar potential, normalized by the radial integral from the origin, and an `F`-adjoint
residual `Fᵀ p` with `p` a gradient is the pullback of a scalar gradient under the frame.

The second half shows that the smooth representative of a solenoidal L² class has zero pointwise
divergence, which is the constraint `d·B = 0` of (3.19).

## Main results

* `gradientSpace_radial_potential`: smooth gradient-space fields are gradients of their radial
  potential.
* `weighted_pressure_has_potential`: the same for the `F`-adjoint pressure residual.
* `representative_divergence`: solenoidal fields have pointwise divergence-free representatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

section

noncomputable section

namespace Euler.MeanPressure

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  Euler.CanonicalGraphPotential Euler.MeanCoefficients
open scoped ContDiff Gradient

/-- A linear map on ℝ³ is symmetric as soon as its coordinate matrix is symmetric, `⟪L eᵢ, eⱼ⟫ =
⟪eᵢ, L eⱼ⟫`. -/
private theorem symmetry_of_coordinates (L : ℝ^3 →L[ℝ] ℝ^3)
    (hL : ∀ i j, (L (EuclideanSpace.single i 1)) j = (L (EuclideanSpace.single j 1)) i)
    (a b : ℝ^3) : ⟪L a, b⟫_ℝ = ⟪L b, a⟫_ℝ := by
  let B : LinearMap.BilinForm ℝ ℝ^3 := (innerₗ ℝ^3).comp L.toLinearMap
  have hB : LinearMap.BilinForm.IsSymm B :=
    (LinearMap.BilinForm.isSymm_iff_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
        (fun i j ↦ by
      change ⟪L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i),
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j⟫_ℝ =
        ⟪L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j),
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i⟫_ℝ
      simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] using hL i j)
  exact hB.eq a b

/-- Smooth representatives of the closed gradient space have a scalar potential. -/
private theorem gradientSpace_has_potential (p : L2) (hp : p ∈ gradientSpace)
    (g : ℝ^3 → ℝ^3) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ∃ q : ℝ^3 → ℝ, ContDiff ℝ ∞ q ∧ ∀ x, ∇ q x = g x := by
  apply Euler.GraphPullback.exists_potential_of_symmetric_fderiv g hg
  intro x a b
  exact symmetry_of_coordinates (fderiv ℝ g x)
    (gradientSpace_classical_curl_zero p hp g hrep hg x) a b

/-- A smooth representative `g` of a field in the closed gradient space is the gradient of the
radial potential `radialPotential g`, which is smooth and vanishes at the origin. -/
theorem gradientSpace_radial_potential (p : L2) (hp : p ∈ gradientSpace)
    (g : ℝ^3 → ℝ^3) (hrep : p =ᵐ[volume] g) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (radialPotential g) ∧ radialPotential g 0 = 0 ∧
      ∀ x, ∇ (radialPotential g) x = g x := by
  obtain ⟨q, hq, hgrad⟩ := gradientSpace_has_potential p hp g hrep hg
  exact ⟨radialPotential_smooth g hg.continuous q hq hgrad,
    radialPotential_zero g, radialPotential_gradient g hg.continuous q hq hgrad⟩

/-- If `Fᵀ r` lies in the closed gradient space and `g` is a smooth representative of `r`, then `x ↦
F(x)ᵀ g(x)` is the gradient of its radial potential. -/
theorem weighted_pressure_has_potential (F FT : Field) (hFT : ∀ x, FT x = (F x).adjoint)
    (r : L2) (hr : (multiplier F).adjoint r ∈ gradientSpace)
    (g : ℝ^3 → ℝ^3) (hrep : r =ᵐ[volume] g)
    (hg : ContDiff ℝ ∞ (fun x ↦ (F x).adjoint (g x))) :
    ContDiff ℝ ∞ (radialPotential (fun x ↦ (F x).adjoint (g x))) ∧
      radialPotential (fun x ↦ (F x).adjoint (g x)) 0 = 0 ∧
      ∀ x, ∇ (radialPotential (fun x ↦ (F x).adjoint (g x))) x =
        (F x).adjoint (g x) := by
  apply gradientSpace_radial_potential ((multiplier F).adjoint r) hr
    (fun x ↦ (F x).adjoint (g x)) ?_ hg
  rw [← multiplier_adjoint F FT hFT]
  filter_upwards [multiplier_ae FT r, hrep] with x hx hrx
  rw [hx, hrx, hFT]

end Euler.MeanPressure

end

end

section

/-! ## Divergence and pressure identities

Classical divergence and pressure identities for the reconstructed mean fields.
-/

noncomputable section

namespace EulerMeanClassical

open MeasureTheory InnerProductSpace EulerSmoothLimit EulerMeanSolenoidal
  Euler.MeanSmoothRepresentative Euler.MeanPressure Euler.CanonicalGraphPotential
open scoped ContDiff Gradient

/-- The smooth representative of a solenoidal L² field has zero divergence at every point. -/
theorem solenoidal_representative_divergence (u : L2) (hu : u ∈ solenoidalSpace)
    (f : ℝ^3 → ℝ^3) (hf : ContDiff ℝ ∞ f) (hrep : u =ᵐ[volume] f) :
    ∀ x, divergence f x = 0 := by
  have he : divergence f = coordinateTrace ∘ fderiv ℝ f := by
    funext x
    exact (coordinateTrace_eq_linearTrace (fderiv ℝ f x)).symm
  have hc : Continuous (divergence f) := by
    rw [he]
    exact coordinateTrace.continuous.comp (hf.fderiv_right (m := ∞) (by simp)).continuous
  have hz : divergence f =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable (fun φ hφ hcφ ↦ by
      have hw := weak_divergence_test hu φ hcφ hφ
      have hi := gradient_test_integration_by_parts f hf φ hcφ hφ
      have heq : (∫ x, ⟪∇ φ x, u x⟫_ℝ) = ∫ x, ⟪∇ φ x, f x⟫_ℝ := by
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
      change (∫ x, φ x * divergence f x) = 0
      rw [heq, hi] at hw
      exact neg_eq_zero.mp hw)
  intro x
  exact congrFun (Measure.eq_of_ae_eq hz hc continuous_const) x

/-- The smooth representative of a solenoidal field with smooth translation orbit has zero
divergence at every point. -/
theorem representative_divergence (u : L2) (hu : u ∈ solenoidalSpace) (hs : SmoothOrbit u) :
    ∀ x, divergence (representative u hs) x = 0 :=
  solenoidal_representative_divergence u hu (representative u hs)
    (representative_smooth u hs) (representative_ae u hs)

end EulerMeanClassical

end

end
