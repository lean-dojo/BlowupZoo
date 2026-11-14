/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Difference.ConservativeDifference

/-!
# Compact time tests of the conservative pressure identity

The temporal test has topological support inside the open time interval. The
spatial test is smooth and compactly supported. Consequently all pairings are
ordinary Lebesgue integrals even when the pressure grows at spatial infinity.

## Main results

* `pressure_time_identity`: the compact pressure-gradient identity integrated against a time
  test.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the time-averaged conservative form of (10.15).
-/


noncomputable section

open PDE (laplacian)
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff

namespace NavierStokesR3.PressureTemporalIdentity

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness
open ConservativeDifference
open Comparison (tensorDiff)
open PDE (contDiff_top_partialDeriv)

/-- A time cutoff supported in an open set turns a continuous function on
that set into a globally continuous product, regardless of its values outside. -/
theorem continuous_cutoff_mul {a F : ℝ → ℝ} {s : Set ℝ}
    (ha : Continuous a) (hF : ContinuousOn F s) (hs : IsOpen s)
    (hsupp : tsupport a ⊆ s) : Continuous (fun t ↦ a t * F t) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t ∈ tsupport a
  · exact ha.continuousAt.mul ((hF t (hsupp ht)).continuousAt (hs.mem_nhds (hsupp ht)))
  · apply (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds ht] with r hr
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]

/-- The spatial pairing of a velocity component with a compact test is continuous in time. -/
private theorem component_test_continuousOn {T : ℝ} {w : VelocityField} {ψ : ℝ^3 → ℝ}
    (hw : ContinuousOn w (Comparison.slab 0 T))
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    ContinuousOn (fun t ↦ ∫ x, w (t, x) k * ψ x) (Icc 0 T) := by
  have hF : ContinuousOn (fun z : SpaceTime ↦ w z k * ψ z.2) (Icc 0 T ×ˢ univ) :=
    ((EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hw).mul
      (hψ.comp continuous_snd).continuousOn
  apply CompactTimeIntegral.continuousOn_integral hcψ hF
  intro t _ x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The spatial pairing of the time derivative of a velocity component with a compact
test is continuous in time. -/
private theorem component_time_test_continuousOn {T : ℝ} {w : VelocityField} {ψ : ℝ^3 → ℝ}
    (hw : ContDiffOn ℝ ∞ w (Comparison.slab 0 T))
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    ContinuousOn (fun t ↦ ∫ x, temporalDerivative w t x k * ψ x) (Ioo 0 T) := by
  have htime : ContinuousOn (fun z : SpaceTime ↦ temporalDerivative w z.1 z.2)
      (Ioo 0 T ×ˢ univ) := by
    simpa only [temporalDerivative, deriv] using
      CompactTimeIntegral.continuousOn_timeDeriv_of_contDiffOn (hw.of_le (by simp))
  have hF : ContinuousOn (fun z : SpaceTime ↦ temporalDerivative w z.1 z.2 k * ψ z.2)
      (Ioo 0 T ×ˢ univ) :=
    ((EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn htime).mul
      (hψ.comp continuous_snd).continuousOn
  apply CompactTimeIntegral.continuousOn_integral hcψ hF
  intro t _ x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The spatial pairing of a tensor component with a compact test is continuous in time. -/
theorem tensor_test_continuousOn {T : ℝ} {u v : VelocityField} {ψ : ℝ^3 → ℝ}
    (hu : ContinuousOn u (Comparison.slab 0 T))
    (hv : ContinuousOn v (Comparison.slab 0 T))
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (i j : Fin 3) :
    ContinuousOn (fun t ↦ ∫ x, tensorDiff u v t i j x * ψ x) (Icc 0 T) := by
  have hucomp (k : Fin 3) : ContinuousOn (fun z : SpaceTime ↦ u z k) (Comparison.slab 0 T) :=
    (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hu
  have hvcomp (k : Fin 3) : ContinuousOn (fun z : SpaceTime ↦ v z k) (Comparison.slab 0 T) :=
    (EuclideanSpace.proj k : ℝ^3 →L[ℝ] ℝ).continuous.comp_continuousOn hv
  have hF : ContinuousOn (fun z : SpaceTime ↦ tensorDiff u v z.1 i j z.2 * ψ z.2)
      (Icc 0 T ×ˢ univ) :=
    (((hucomp i).mul (hucomp j)).sub ((hvcomp i).mul (hvcomp j))).mul
      (hψ.comp continuous_snd).continuousOn
  apply CompactTimeIntegral.continuousOn_integral hcψ hF
  intro t _ x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The compact pressure-gradient identity integrated against a time test, as set
integrals over the closed time interval. Both derivatives of the velocity move to the
two test functions: the time derivative by integration by parts in time. -/
theorem pressure_time_identity {T : ℝ} {u v : VelocityField}
    {p q : PressureField} {a : ℝ → ℝ} {ψ : ℝ^3 → ℝ}
    (hT : 0 < T)
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T))
    (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (hdivu : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence u t x = 0)
    (hdivv : ∀ t ∈ Ioo 0 T, ∀ x, spatialDivergence v t x = 0)
    (hNS : ∀ t ∈ Ioo 0 T, ∀ x,
      navierStokesResidual u p t x = navierStokesResidual v q t x)
    (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ Ioo 0 T)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (k : Fin 3) :
    (∫ t in Icc (0 : ℝ) T, a t *
      (∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x)) =
      (∫ t in Icc (0 : ℝ) T, a t * (∫ x, (u - v) (t, x) k * laplacian ψ x)) +
      (∫ t in Icc (0 : ℝ) T, deriv a t * (∫ x, (u - v) (t, x) k * ψ x)) +
      (∫ t in Icc (0 : ℝ) T, a t *
        (∑ i : Fin 3, ∫ x, tensorDiff u v t k i x * ∂[i] ψ x)) := by
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
  let W : ℝ → ℝ := fun t ↦ ∫ x, (u - v) (t, x) k * ψ x
  let D : ℝ → ℝ := fun t ↦ ∫ x, temporalDerivative (u - v) t x k * ψ x
  let L : ℝ → ℝ := fun t ↦ ∫ x, (u - v) (t, x) k * laplacian ψ x
  let G : ℝ → ℝ := fun t ↦ ∑ i : Fin 3,
    ∫ x, tensorDiff u v t k i x * ∂[i] ψ x
  let P : ℝ → ℝ := fun t ↦ ∫ x, ∂[k] (fun y ↦ (p - q) (t, y)) x * ψ x
  have hW : ContinuousOn W (Icc 0 T) :=
    component_test_continuousOn (hu.sub hv).continuousOn hψ.continuous hcψ k
  have hD : ContinuousOn D (Ioo 0 T) :=
    component_time_test_continuousOn (hu.sub hv) hψ.continuous hcψ k
  have hL : ContinuousOn L (Icc 0 T) :=
    component_test_continuousOn (hu.sub hv).continuousOn
      (hψ.coordinate_laplacian (k := 0) (by simp)).continuous hcψ.coordinate_laplacian k
  have hG : ContinuousOn G (Icc 0 T) :=
    continuousOn_finsetSum _ (fun i _ ↦ tensor_test_continuousOn hu.continuousOn hv.continuousOn
      (contDiff_top_partialDeriv hψ).continuous (hcψ.partialDeriv i) k i)
  have hiD : IntervalIntegrable (fun t ↦ a t * D t) volume 0 T :=
    (continuous_cutoff_mul ha.continuous hD isOpen_Ioo hsupp).intervalIntegrable _ _
  -- Integration by parts in time: the test vanishes at both endpoints.
  have hparts : (∫ t in (0 : ℝ)..T, a t * D t) =
      -(∫ t in (0 : ℝ)..T, deriv a t * W t) := by
    have hda : Continuous (deriv a) := by
      change Continuous (fun t ↦ fderiv ℝ a t 1)
      exact ((ha.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiff_const).continuous
    have hi₁ : IntervalIntegrable (fun t ↦ deriv a t * W t) volume 0 T :=
      ContinuousOn.intervalIntegrable_of_Icc hT.le (hda.continuousOn.mul hW)
    have hprod (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt (fun r ↦ a r * W r) (deriv a t * W t + a t * D t) t :=
      ((ha.differentiable (by simp) t).hasDerivAt).mul
        (component_test_hasDerivAt (hu.sub hv) ht hψ hcψ k)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (ha.continuous.continuousOn.mul hW) hprod (hi₁.add hiD)
    have ha0 : a 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl 0 (hsupp h).1
    have haT : a T = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl T (hsupp h).2
    rw [intervalIntegral.integral_add hi₁ hiD, Pi.mul_apply, Pi.mul_apply, ha0, haT, zero_mul,
      zero_mul, sub_self] at hFTC
    linarith
  have hiL : IntervalIntegrable (fun t ↦ a t * L t) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le (ha.continuous.continuousOn.mul hL)
  have hiG : IntervalIntegrable (fun t ↦ a t * G t) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT.le (ha.continuous.continuousOn.mul hG)
  have hiLD : IntervalIntegrable (fun t ↦ a t * L t - a t * D t) volume 0 T := hiL.sub hiD
  have hpoint : (fun t ↦ a t * P t) = (fun t ↦ a t * L t - a t * D t + a t * G t) := by
    funext t
    by_cases ht : t ∈ Ioo 0 T
    · have h := weak_pressure_gradient_on_slab hu hv hp hq ht (hdivu t ht) (hdivv t ht)
        (hNS t ht) hψ hcψ k
      change P t = L t - D t + G t at h
      rw [h]
      ring
    · have hat : a t = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hsupp h))
      simp only [hat, zero_mul, sub_zero, add_zero]
  change (∫ t in (0 : ℝ)..T, a t * P t) =
    (∫ t in (0 : ℝ)..T, a t * L t) + (∫ t in (0 : ℝ)..T, deriv a t * W t) +
      (∫ t in (0 : ℝ)..T, a t * G t)
  rw [hpoint, intervalIntegral.integral_add hiLD hiG, intervalIntegral.integral_sub hiL hiD,
    hparts]
  ring


end NavierStokesR3.PressureTemporalIdentity
