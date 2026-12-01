/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.MeasureTheory.LpNorm

public import Euler.Mean.Localization.MollifierLimit
public import Euler.Mean.Harmonic.Decomposition
import Euler.Mean.Harmonic.Regularity.Mollification
public import Euler.Mean.Localization.LocalL2Energy
import Euler.Mean.Localization.L2Scaling

/-!
# Scaled interior bounds for weak harmonic fields

The interior bound for smooth harmonic functions passes to weakly harmonic L² vector fields
through mollification and componentwise testing. Rescaling to a ball of radius `R` gives
`|u(x)|² ≤ C R⁻³ ‖u‖₂²` on `B_{R/4}`. Integrating over the ball of radius `R r` with `r ≤ 1/4`
gives the local mass bound `C_B r³ ‖u‖²`, the harmonic half of (3.23). The radius `R` cancels,
so `C_B = weakHarmonicSmallBallConstant` is absolute.

## Main definitions

* `weakHarmonicSmallBallConstant`: the absolute constant `C_B`.

## Main results

* `weakHarmonic_pointwise_scaled`: the scaled pointwise bound on `B_{R/4}`.
* `weakHarmonic_scaled_smallBall_energy`: the harmonic half of (3.23).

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

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

/-- Each coordinate of an L² vector field is in L². -/
private theorem memLp_component (u : ℝ^3 → ℝ^3) (hu : MemLp u 2 volume)
    (i : Fin 3) : MemLp (fun x ↦ u x i) 2 volume :=
  (EuclideanSpace.proj i : ℝ^3 →L[ℝ] ℝ).comp_memLp' hu

/-- `Δ(φ v) = (Δφ) v` for a constant vector `v`. -/
private theorem laplacian_scalar_smul_vector (φ : ℝ^3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (v : ℝ^3) (x : ℝ^3) :
    Δ (fun y ↦ φ y • v) x = Δ φ x • v := by
  let L : ℝ →L[ℝ] ℝ^3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  exact ((hφ.of_le (by simp)).contDiffAt).laplacian_CLM_comp_left (l := L)

/-- Testing a vector distribution along each fixed coordinate gives scalar weak harmonicity. -/
private theorem scalarWeakHarmonicOn_of_vector_tests (U : Set ℝ^3) (u : ℝ^3 → ℝ^3)
    (hu : ∀ φ : ℝ^3 → ℝ^3, HasCompactSupport φ → ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ x, ⟪u x, Δ φ x⟫_ℝ) = 0) (i : Fin 3) :
    ScalarWeakHarmonicOn U (fun x ↦ u x i) := by
  intro φ hc hs ht
  let e : ℝ^3 := EuclideanSpace.single i 1
  have hcs : HasCompactSupport (fun x ↦ φ x • e) := hc.smul_right (f' := fun _ ↦ e)
  have hss : ContDiff ℝ ∞ (fun x ↦ φ x • e) := hs.smul contDiff_const
  have hts : tsupport (fun x ↦ φ x • e) ⊆ U :=
    (tsupport_smul_subset_left φ (fun _ ↦ e)).trans ht
  have H := hu (fun x ↦ φ x • e) hcs hss hts
  calc
    _ = ∫ x, ⟪u x, Δ (fun y ↦ φ y • e) x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [laplacian_scalar_smul_vector φ hs e x]
      simp only [inner_smul_right, e, EuclideanSpace.inner_single_right, one_mul,
        RCLike.conj_to_real]
      ring
    _ = 0 := H

/-- The squared L² norm of a vector field is the sum of those of its coordinates. -/
private theorem sum_component_energy (u : ℝ^3 → ℝ^3) (hu : MemLp u 2 volume) :
    (∑ i : Fin 3, lpNorm (fun x ↦ u x i) 2 volume ^ 2) = lpNorm u 2 volume ^ 2 := by
  simp_rw [← (memLp_component u hu _).integral_sq_eq_lpNorm_sq]
  rw [lpNorm_sq_eq_integral_norm_sq u hu,
    ← integral_finsetSum _ (fun i _ ↦ (memLp_two_iff_integrable_sq
      (memLp_component u hu i).aestronglyMeasurable).1 (memLp_component u hu i))]
  apply integral_congr_ae
  filter_upwards [] with x
  exact (EuclideanSpace.real_norm_sq_eq (u x)).symm

/-- If each coordinate of `u` satisfies `u_i² ≤ C ‖u_i‖₂²` almost everywhere on `U`, then `|u|² ≤ C
‖u‖₂²` almost everywhere on `U`. -/
private theorem ae_vector_bound_of_component_bounds (u : ℝ^3 → ℝ^3) (hu : MemLp u 2 volume)
    (U : Set ℝ^3) (C : ℝ)
    (hc : ∀ i : Fin 3, ∀ᵐ x ∂volume,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y ↦ u y i) 2 volume ^ 2) :
    ∀ᵐ x ∂volume, x ∈ U → ‖u x‖ ^ 2 ≤ C * lpNorm u 2 volume ^ 2 := by
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin 3,
      x ∈ U → u x i ^ 2 ≤ C * lpNorm (fun y ↦ u y i) 2 volume ^ 2 :=
    ae_all_iff.2 hc
  filter_upwards [hall] with x hx
  intro hxU
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_component_energy u hu, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ ↦ hx i hxU)

end EulerMeanHarmonic

end

end

section

/-! ## The interior bound for weak `L²` solutions -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerMeanSolenoidal

/-- A weakly harmonic scalar L² function on `B_1` satisfies `f² ≤ harmonicQuarterBallConstant ·
‖f‖₂²` almost everywhere on `B̄_{1/4}`. -/
private theorem weakScalarHarmonic_pointwise (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume)
    (hh : ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) 1) f) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : ℝ^3) (1/4 : ℝ) →
      f x ^ 2 ≤ harmonicQuarterBallConstant * lpNorm f 2 volume ^ 2 := by
  apply ae_bound_of_scalarMollification_bound f hf
  intro n x hx
  calc
    _ ≤ harmonicQuarterBallConstant *
        lpNorm (scalarMollification (interiorMollifier n) f) 2 volume ^ 2 :=
      harmonic_pointwise_quarterBall_sq _
        (scalarMollification_smooth (interiorMollifier n) f hf)
        (scalarMollification_memLp (interiorMollifier n) f hf)
        (interiorMollifier_harmonic f hf hh n) x hx
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (scalarMollification_energy_le (interiorMollifier n) f hf)
      harmonicQuarterBallConstant_nonneg

/-- The small-ball constant `C_B = (4π/3) C_{1/4}`, with `C_{1/4} =
harmonicQuarterBallConstant`. -/
def weakHarmonicSmallBallConstant : ℝ := (Real.pi * 4 / 3) * harmonicQuarterBallConstant

/-- The small-ball constant is nonnegative. -/
theorem weakHarmonicSmallBallConstant_nonneg : 0 ≤ weakHarmonicSmallBallConstant := by
  unfold weakHarmonicSmallBallConstant
  exact mul_nonneg (by positivity) harmonicQuarterBallConstant_nonneg

end EulerMeanHarmonic

end

end

section

/-! ## Scale-independent local `L²` control of weak harmonic fields -/

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace EulerMeanSolenoidal

/-- Scaled interior bound: a weakly harmonic scalar on `B_R` satisfies `f² ≤ C_{1/4} R⁻³ ‖f‖₂²`
a.e. on `B_{R/4}`. -/
private theorem weakScalarHarmonic_pointwise_scaled (f : ℝ^3 → ℝ) (hf : MemLp f 2 volume)
    (R : ℝ) (hR : 0 < R) (hh : ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) R) f) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : ℝ^3) (R/4) →
      f x ^ 2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * lpNorm f 2 volume ^ 2 := by
  have hs := weakScalarHarmonic_pointwise (fun x ↦ f (R • x))
    (memLp_dilation f hf R hR.ne') (scalarWeakHarmonicOn_dilation f R hR hh)
  have ht := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR.ne')).ae hs
  filter_upwards [ht] with x hx
  intro hxball
  have hxsmall : R⁻¹ • x ∈ Metric.closedBall (0 : ℝ^3) (1/4 : ℝ) := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hxball ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc
      R⁻¹ * ‖x‖ ≤ R⁻¹ * (R/4) := mul_le_mul_of_nonneg_left hxball (inv_nonneg.mpr hR.le)
      _ = 1/4 := by field_simp
  have H := hx hxsmall
  have heval : R • (R⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [heval, lpNorm_dilation_sq f hf R hR] at H
  simpa only [mul_assoc] using H

/-- Scaled interior bound for weakly harmonic L² vector fields on `B_R`. -/
theorem weakHarmonic_pointwise_scaled (u : L2) (R : ℝ) (hR : 0 < R)
    (hu : WeakHarmonicOn (Metric.ball (0 : ℝ^3) R) u) :
    ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : ℝ^3) (R/4) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 := by
  have H := ae_vector_bound_of_component_bounds (u : ℝ^3 → ℝ^3) (Lp.memLp u)
    (Metric.closedBall (0 : ℝ^3) (R/4)) (harmonicQuarterBallConstant * (R^3)⁻¹)
    (fun i ↦ weakScalarHarmonic_pointwise_scaled (fun x ↦ u x i)
      (memLp_component u (Lp.memLp u) i) R hR
      (scalarWeakHarmonicOn_of_vector_tests _ u hu i))
  simpa only [lpNorm_coe_L2] using H

/-- Local mass bound for a weakly harmonic L² field on `B_R`: its energy on `B_{Rr}` is at most `C_B
r³ ‖u‖²` for `0 ≤ r ≤ 1/4`, with no dependence on `R`. -/
theorem weakHarmonic_scaled_smallBall_energy (u : L2) (R : ℝ) (hR : 0 < R)
    (hu : WeakHarmonicOn (Metric.ball (0 : ℝ^3) R) u)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4) :
    localL2Energy (Metric.ball (0 : ℝ^3) (R*r)) u ≤
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := by
  have hrr : R*r ≤ R/4 := by nlinarith
  have hb : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : ℝ^3) (R*r) →
      ‖u x‖^2 ≤ (harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2 := by
    filter_upwards [weakHarmonic_pointwise_scaled u R hR hu] with x hx
    intro hxball
    exact hx ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hrr)) hxball)
  have H := localL2Energy_ball_le_of_ae_bound u
    ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) (R*r) (mul_nonneg hR.le hr) hb
  have heq : (Real.pi * 4 / 3) * (R*r)^3 *
      ((harmonicQuarterBallConstant * (R^3)⁻¹) * ‖u‖^2) =
      weakHarmonicSmallBallConstant * r^3 * ‖u‖^2 := by
    unfold weakHarmonicSmallBallConstant
    field_simp
  exact H.trans_eq heq

end EulerMeanHarmonic

end

end
