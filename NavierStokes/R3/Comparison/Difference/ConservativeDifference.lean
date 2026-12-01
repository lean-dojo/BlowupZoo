/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup
import NavierStokes.R3.Energy.Compact
import PDE.DistributionTheory.TestFunction.IntegrationByParts
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Commutation
import PDE.FDeriv.Laplacian.Intrinsic
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Conservative difference equations tested on compactly supported functions

The difference of two solutions satisfies an equation in divergence form: the advection
terms combine into `∑ᵢ ∂ᵢ(uₖuᵢ - vₖvᵢ)` (`tensorDiff_divergence`), which can be moved onto a
compactly supported test function by integration by parts. These identities feed the
pressure reconstruction and the localized energy estimate of Lemma 10.5. All integrals use
Lebesgue measure on `ℝ³`, and only the test function needs compact support. The scalar
Laplacian is LeanPDE's coordinate `laplacian`, and LeanPDE's `integral_mul_laplacian_eq` moves it
onto the test function.

## Main results

* `tensorDiff_divergence`: the advection difference in divergence form.
* `conservative_difference_equation`: the conservative equation for a difference of solutions.
* `weak_pressure_poisson`: the pressure difference solves the tested Poisson equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: equation (10.15) in conservative form and the Poisson equation for `π`.
-/


noncomputable section

open PDE (laplacian)
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.ConservativeDifference

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open Comparison (tensorDiff)
open PDE (contDiff_top_partialDeriv fderiv_apply_eq_sum_smul_partialDeriv partialDeriv_apply
    partialDeriv_mul partialDeriv_sub)

/-- The advection tensor difference is smooth. -/
private theorem tensorDiff_contDiff {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x))) (i j : Fin 3) :
    ContDiff ℝ ∞ (tensorDiff u v t i j) :=
  ((component_contDiff hu i).mul (component_contDiff hu j)).sub
    ((component_contDiff hv i).mul (component_contDiff hv j))

/-- For divergence-free fields, `∑ᵢ ∂ᵢ(uₖuᵢ - vₖvᵢ)` is the `k`th component of the difference
of advection terms. -/
private theorem tensorDiff_divergence {u v : VelocityField} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ u (t, x)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ v (t, x)))
    (x : ℝ^3) (k : Fin 3)
    (hdivu : spatialDivergence u t x = 0)
    (hdivv : spatialDivergence v t x = 0) :
    (∑ i : Fin 3, ∂[i] (tensorDiff u v t k i) x) = advection u t x k - advection v t x k := by
  have hdiv {w : VelocityField} (hw : ContDiff ℝ ∞ (fun x : ℝ^3 ↦ w (t, x)))
      (hdivw : spatialDivergence w t x = 0) :
      (∑ i : Fin 3, ∂[i] (fun y ↦ w (t, y) k * w (t, y) i) x) = advection w t x k := by
    have hmul (i : Fin 3) : ∂[i] (fun y ↦ w (t, y) k * w (t, y) i) x =
        w (t, x) k * ∂[i] (fun y ↦ w (t, y) i) x +
          w (t, x) i * ∂[i] (fun y ↦ w (t, y) k) x := by
      rw [partialDeriv_mul ((component_contDiff hw k).differentiable (by simp) x)
        ((component_contDiff hw i).differentiable (by simp) x)]
      ring
    have hadv : advection w t x k =
        ∑ i : Fin 3, w (t, x) i * ∂[i] (fun y ↦ w (t, y) k) x :=
      (fderiv_component hw k x (w (t, x))).symm.trans
        (fderiv_apply_eq_sum_smul_partialDeriv _ _ _)
    have hdivw' : (∑ i : Fin 3, ∂[i] (fun y ↦ w (t, y) i) x) = 0 := by
      simp_rw [← partialDeriv_apply _ _ (hw.differentiable (by simp) x)]
      exact hdivw
    rw [Finset.sum_congr rfl fun i _ ↦ hmul i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hadv, hdivw', mul_zero, zero_add]
  have hsub (i : Fin 3) : ∂[i] (tensorDiff u v t k i) x =
      ∂[i] (fun y ↦ u (t, y) k * u (t, y) i) x -
        ∂[i] (fun y ↦ v (t, y) k * v (t, y) i) x :=
    partialDeriv_sub
      (((component_contDiff hu k).mul (component_contDiff hu i)).differentiable (by simp) x)
      (((component_contDiff hv k).mul (component_contDiff hv i)).differentiable (by simp) x)
  rw [Finset.sum_congr rfl fun i _ ↦ hsub i, Finset.sum_sub_distrib, hdiv hu hdivu,
    hdiv hv hdivv]

/-- The conservative equation for a difference of smooth solutions having the same
viscosity-one residual. -/
private theorem conservative_difference_equation {u v : VelocityField} {p q : PressureField}
    {t : ℝ} {x : ℝ^3}
    (hu : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ u (t, y)))
    (hv : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ v (t, y)))
    (hp : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ p (t, y)))
    (hq : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ q (t, y)))
    (htu : DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x)) t)
    (htv : DifferentiableAt ℝ (fun s : ℝ ↦ v (s, x)) t)
    (hdivu : spatialDivergence u t x = 0)
    (hdivv : spatialDivergence v t x = 0)
    (hNS : navierStokesResidual u p t x = navierStokesResidual v q t x)
    (k : Fin 3) :
    temporalDerivative (u - v) t x k = spatialLaplacian (u - v) t x k -
      (∑ i : Fin 3, ∂[i] (tensorDiff u v t k i) x) -
      ∂[k] (fun y ↦ (p - q) (t, y)) x := by
  have heq := congrArg (fun z : ℝ^3 ↦ z k)
    (difference_equation hu hv hp hq htu htv hNS)
  have hadv := congrArg (fun z : ℝ^3 ↦ z k) (advection_difference hu hv x)
  have hgrad : pressureGradient (p - q) t x k = ∂[k] (fun y ↦ (p - q) (t, y)) x := by
    change (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ)
      (∑ i : Fin 3, ∂[i] (fun y ↦ (p - q) (t, y)) x • coordinateVector i) = _
    simp [map_sum, coordinateVector]
  simp only [PiLp.sub_apply, PiLp.add_apply] at heq hadv
  rw [hgrad] at heq
  rw [tensorDiff_divergence hu hv x k hdivu hdivv]
  linarith

/-- A continuous function times a compactly supported continuous test function is integrable. -/
theorem integrable_mul_test {f ψ : ℝ^3 → ℝ} (hf : Continuous f)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x ↦ f x * ψ x) :=
  (hf.mul hψ).integrable_of_hasCompactSupport hcψ.mul_left

/-- Testing the conservative equation at an interior time of the slab against a compact
scalar test moves every spatial derivative off the velocity difference and the tensor
difference. No global integrability assumption is imposed on either pressure. -/
theorem weak_pressure_gradient_on_slab {a b t : ℝ} {u v : VelocityField}
    {p q : PressureField} {ψ : ℝ^3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab a b))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab a b))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab a b))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab a b))
    (ht : t ∈ Ioo a b)
    (hdivu : ∀ x, spatialDivergence u t x = 0)
    (hdivv : ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x) =
      (∫ x, (u - v) (t, x) k * laplacian ψ x) -
      (∫ x, temporalDerivative (u - v) t x k * ψ x) +
      ∑ i : Fin 3, ∫ x, tensorDiff u v t k i x * ∂[i] ψ x := by
  have ht' := Ioo_subset_Icc_self ht
  have hu' := hu.contDiff_prodMk_right ht'
  have hv' := hv.contDiff_prodMk_right ht'
  have hw : ContDiff ℝ ∞ (fun y ↦ (u - v) (t, y)) := hu'.sub hv'
  have hce (x : ℝ^3) := conservative_difference_equation hu' hv' (hp.contDiff_prodMk_right ht')
    (hq.contDiff_prodMk_right ht') (time_differentiable_at_interior hu ht x)
    (time_differentiable_at_interior hv ht x) (hdivu x) (hdivv x) (hNS x) k
  have hL : Continuous (fun x ↦ spatialLaplacian (u - v) t x k) :=
    (component_contDiff (spatialLaplacian_contDiff hw) k).continuous
  have hG : Continuous (fun x ↦ ∑ i : Fin 3, ∂[i] (tensorDiff u v t k i) x) :=
    (ContDiff.sum fun i _ ↦
      contDiff_top_partialDeriv (tensorDiff_contDiff hu' hv' k i)).continuous
  have hdt : Continuous (fun x ↦ temporalDerivative (u - v) t x k) := by
    simp_rw [hce]
    exact (hL.sub hG).sub (contDiff_top_partialDeriv
      ((hp.contDiff_prodMk_right ht').sub (hq.contDiff_prodMk_right ht'))).continuous
  have hiL := integrable_mul_test hL hψ.continuous hcψ
  have hidt := integrable_mul_test hdt hψ.continuous hcψ
  have hpoint : (fun x ↦ ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x) =
      (fun x ↦ spatialLaplacian (u - v) t x k * ψ x -
        temporalDerivative (u - v) t x k * ψ x -
        (∑ i : Fin 3, ∂[i] (tensorDiff u v t k i) x) * ψ x) := by
    funext x
    rw [hce x]
    ring
  -- The vector Laplacian of `u - v` has components the scalar Laplacians of `uₖ - vₖ`.
  have hLap : (∫ x, spatialLaplacian (u - v) t x k * ψ x) =
      ∫ x, (u - v) (t, x) k * laplacian ψ x := by
    have hcomp (x : ℝ^3) : spatialLaplacian (u - v) t x k =
        laplacian (fun y ↦ (u - v) (t, y) k) x := by
      change laplacian (fun y ↦ (u - v) (t, y)) x k = _
      rw [(hw.contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian,
        (hw.contDiffAt.of_le (by simp)).laplacian_apply,
        ((component_contDiff hw k).contDiffAt.of_le (by simp)).coordinate_laplacian_eq_laplacian]
    simp_rw [hcomp]
    simpa only [mul_comm] using PDE.DistributionTheory.integral_mul_laplacian_eq
      (g := fun y ↦ (u - v) (t, y) k) (hψ.of_le (by simp))
      ((component_contDiff hw k).of_le (by simp)) hcψ
  -- One integration by parts in each direction moves `∂ᵢ` off the tensor difference.
  have hT : (∫ x, (∑ i : Fin 3, ∂[i] (tensorDiff u v t k i) x) * ψ x) =
      -(∑ i : Fin 3, ∫ x, tensorDiff u v t k i x * ∂[i] ψ x) := by
    have hi (i : Fin 3) :
        Integrable (fun x ↦ ∂[i] (tensorDiff u v t k i) x * ψ x) :=
      integrable_mul_test (contDiff_top_partialDeriv (tensorDiff_contDiff hu' hv' k i)).continuous
        hψ.continuous hcψ
    simp only [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ ↦ hi i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [mul_comm] using PDE.Analysis.integral_mul_partialDeriv_eq_neg i
      (hψ.of_le (by simp)) ((tensorDiff_contDiff hu' hv' k i).of_le (by simp)) hcψ
  have hiLD : Integrable (fun x ↦ spatialLaplacian (u - v) t x k * ψ x -
      temporalDerivative (u - v) t x k * ψ x) := hiL.sub hidt
  rw [hpoint, integral_sub hiLD (integrable_mul_test hG hψ.continuous hcψ),
    integral_sub hiL hidt, hLap, hT]
  ring

/-- A compact scalar test detects the ordinary divergence, even when the
vector field has no compact support. -/
private theorem integral_divergence_free_test {w : ℝ^3 → ℝ^3} {ψ : ℝ^3 → ℝ}
    (hw : ContDiff ℝ ∞ w) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hdiv : ∀ x, (∑ i : Fin 3, ∂[i] w x i) = 0) :
    (∑ i : Fin 3, ∫ x, w x i * ∂[i] ψ x) = 0 := by
  have hi (i : Fin 3) : Integrable (fun x ↦ ψ x * ∂[i] w x i) :=
    Continuous.integrable_of_hasCompactSupport
      (hψ.continuous.mul (component_contDiff (contDiff_top_partialDeriv hw) i).continuous)
      hcψ.mul_right
  have hparts (i : Fin 3) : (∫ x, w x i * ∂[i] ψ x) = -(∫ x, ψ x * ∂[i] w x i) := by
    simp only [partialDeriv_apply i i (hw.differentiable (by simp) _)]
    rw [PDE.Analysis.integral_mul_partialDeriv_eq_neg i
      (hψ.of_le (by simp)) ((component_contDiff hw i).of_le (by simp)) hcψ, neg_neg]
    simp only [mul_comm]
  rw [Finset.sum_congr rfl (fun i _ ↦ hparts i), Finset.sum_neg_distrib]
  have hsum : (∫ x, ψ x * ∑ i : Fin 3, ∂[i] w x i) = ∑ i : Fin 3, ∫ x, ψ x * ∂[i] w x i := by
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ (fun i _ ↦ hi i)
  rw [← hsum]
  simp only [hdiv, mul_zero, integral_zero, neg_zero]

/-- Differentiation of one component paired with a fixed compact spatial
test. The compact support supplies a common spatial domain for differentiation. -/
theorem component_test_hasDerivAt {a b t : ℝ} {w : VelocityField} {ψ : ℝ^3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Comparison.slab a b)) (ht : t ∈ Ioo a b)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    HasDerivAt (fun s ↦ ∫ x, w (s, x) k * ψ x)
      (∫ x, temporalDerivative w t x k * ψ x) t := by
  have hF : ContDiffOn ℝ 1 (fun z : SpaceTime ↦ w z k * ψ z.2)
      (Icc a b ×ˢ univ) :=
    (((EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw).mul
      (hψ.comp contDiff_snd).contDiffOn).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  refine CompactTimeIntegral.hasDerivAt_integral_of_contDiffOn_of_hasDerivAt
    hcψ hF ?_ ht ?_
  · intro s _ x hx
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · intro x
    have htime : HasDerivAt (fun s ↦ w (s, x)) (temporalDerivative w t x) t :=
      (time_differentiable_at_interior hw ht x).hasDerivAt
    exact ((EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t htime).mul_const
      (ψ x)

/-- The time derivative has zero distributional divergence. This follows by
differentiating a compact pairing that is identically zero on the time interval. -/
private theorem integral_time_derivative_divergence_free {a b t : ℝ} {w : VelocityField}
    {ψ : ℝ^3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Comparison.slab a b)) (ht : t ∈ Ioo a b)
    (hdiv : ∀ s ∈ Ioo a b, ∀ x, spatialDivergence w s x = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∑ k : Fin 3, ∫ x, temporalDerivative w t x k * ∂[k] ψ x) = 0 := by
  have hderiv : HasDerivAt
      (fun s ↦ ∑ k : Fin 3, ∫ x, w (s, x) k * ∂[k] ψ x)
      (∑ k : Fin 3, ∫ x, temporalDerivative w t x k * ∂[k] ψ x) t :=
    HasDerivAt.fun_sum fun k _ ↦ component_test_hasDerivAt hw ht
      (contDiff_top_partialDeriv hψ) (hcψ.partialDeriv k) k
  have heq : (fun s ↦ ∑ k : Fin 3, ∫ x, w (s, x) k * ∂[k] ψ x) =ᶠ[𝓝 t]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact integral_divergence_free_test (hw.contDiff_prodMk_right (Ioo_subset_Icc_self hs))
      hψ hcψ (hdiv s hs)
  exact (hderiv.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const t (0 : ℝ))

/-- `∑ₖ ∫ ∂ₖf ∂ₖψ = -∫ f Δψ` for a compactly supported test function `ψ`. -/
private theorem integral_gradient_pairing {f ψ : ℝ^3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∑ k : Fin 3, ∫ x, ∂[k] f x * ∂[k] ψ x) = -(∫ x, f x * laplacian ψ x) := by
  have hparts (k : Fin 3) :
      (∫ x, ∂[k] f x * ∂[k] ψ x) = -(∫ x, f x * ∂[k] ∂[k] ψ x) := by
    simpa only [mul_comm] using PDE.Analysis.integral_mul_partialDeriv_eq_neg k
      (hψ.partialDeriv k) (hf.of_le (by simp)) (hcψ.partialDeriv k)
  have hi (k : Fin 3) :
      Integrable (fun x ↦ f x * ∂[k] ∂[k] ψ x) :=
    integrable_mul_test hf.continuous
      (contDiff_top_partialDeriv (contDiff_top_partialDeriv hψ)).continuous
      ((hcψ.partialDeriv k).partialDeriv k)
  rw [Finset.sum_congr rfl (fun k _ ↦ hparts k), Finset.sum_neg_distrib]
  congr 1
  simp only [laplacian, Finset.mul_sum]
  exact (integral_finsetSum _ (fun k _ ↦ hi k)).symm

/-- The pressure difference solves the compact-test Poisson equation obtained
from the Navier–Stokes residual and incompressibility. No pressure
normalization, growth hypothesis, or integrability at infinity is used. -/
theorem weak_pressure_poisson {a b t : ℝ} {u v : VelocityField}
    {p q : PressureField} {ψ : ℝ^3 → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab a b))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab a b))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab a b))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab a b))
    (ht : t ∈ Ioo a b)
    (hdivu : ∀ s ∈ Ioo a b, ∀ x, spatialDivergence u s x = 0)
    (hdivv : ∀ s ∈ Ioo a b, ∀ x, spatialDivergence v s x = 0)
    (hNS : ∀ x, navierStokesResidual u p t x = navierStokesResidual v q t x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x, (p - q) (t, x) * laplacian ψ x) =
      -(∑ k : Fin 3, ∑ i : Fin 3,
        ∫ x, tensorDiff u v t k i x * ∂[i] ∂[k] ψ x) := by
  have hw : ContDiffOn ℝ ∞ (u - v) (Comparison.slab a b) := hu.sub hv
  have hwspace := hw.contDiff_prodMk_right (Ioo_subset_Icc_self ht)
  have hdivw : ∀ s ∈ Ioo a b, ∀ x, spatialDivergence (u - v) s x = 0 := by
    intro s hs x
    rw [spatialDivergence_sub (hu.contDiff_prodMk_right (Ioo_subset_Icc_self hs))
      (hv.contDiff_prodMk_right (Ioo_subset_Icc_self hs)), hdivu s hs, hdivv s hs, sub_self]
  have hL : (∑ k : Fin 3, ∫ x, (u - v) (t, x) k *
      laplacian (∂[k] ψ) x) = 0 := by
    simp_rw [← PDE.partialDeriv_laplacian _ (hψ.of_le (by simp))]
    exact integral_divergence_free_test hwspace (hψ.coordinate_laplacian (by simp))
      hcψ.coordinate_laplacian (hdivw t ht)
  have hT := integral_time_derivative_divergence_free hw ht hdivw hψ hcψ
  have hsum : (∑ k : Fin 3, ∫ x,
      ∂[k] (fun y ↦ (p - q) (t, y)) x * ∂[k] ψ x) =
      ∑ k : Fin 3, ((∫ x, (u - v) (t, x) k * laplacian (∂[k] ψ) x) -
        (∫ x, temporalDerivative (u - v) t x k * ∂[k] ψ x) +
        ∑ i : Fin 3, ∫ x, tensorDiff u v t k i x * ∂[i] ∂[k] ψ x) := by
    apply Finset.sum_congr rfl
    intro k _
    exact weak_pressure_gradient_on_slab hu hv hp hq ht (hdivu t ht) (hdivv t ht) hNS
      (contDiff_top_partialDeriv hψ) (hcψ.partialDeriv k) k
  rw [integral_gradient_pairing (f := fun y ↦ (p - q) (t, y))
      ((hp.contDiff_prodMk_right (Ioo_subset_Icc_self ht)).sub
        (hq.contDiff_prodMk_right (Ioo_subset_Icc_self ht)))
      hψ hcψ, Finset.sum_add_distrib, Finset.sum_sub_distrib, hL, hT] at hsum
  linarith

end NavierStokesR3.ConservativeDifference
