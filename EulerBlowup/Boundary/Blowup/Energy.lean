/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Interfaces.Statements
public import PDE.FDeriv.PartialDeriv.Regularity

/-!
# The finite energy of a classical axisymmetric solution in the cylinder

## Motivation

Part I, Theorem 2 says that the initial velocity of the blowup has finite energy. Which property
of the solution gives it? (step 6 of the Euler outline, question `bb-steps`)

## The idea

On one period `0 < r < 1`, `|z| ≤ 1` of the meridian plane the energy density is
`r (|u^r|² + |u^z|² + |u^θ|²)` with `u^r = -φ̃_z` and `u^z = φ̃_r + φ̃/r`. The stream function is
`C¹` and the swirl is continuous on the compact closed half-disk of radius `2`, so `∇φ̃` and `u^θ`
are bounded there; since `φ̃(0, z) = 0`, the mean value inequality gives `|φ̃(r, z)| ≤ M r`, so
`φ̃/r` is bounded too. A bounded measurable function is integrable on a set of finite measure.

## Main results

* `IsClassicalAxisymmetricSolutionOn.hasFiniteEnergy`: the velocity of a classical axisymmetric
  solution has finite energy at every time of the solution.

## Relations

The class `IsClassicalAxisymmetricSolutionOn` and `AxisymmetricFields.HasFiniteEnergy` are in
`Interfaces/Statements.lean`. `blowsUpInCylinder_of_isGlobalWallSolution` (`Physical.lean`)
applies the theorem to the lift of the wall solution at every time of `[0, T)`.

## What stays open

Nothing. The theorem uses only the regularity of the class and `φ̃(0, z) = 0`, not the equations.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set MeasureTheory
open scoped ENNReal

set_option linter.missingDocs true

/-- **The velocity of a classical axisymmetric solution has finite energy** at every time of the
solution: `r (|u^r|² + |u^z|² + |u^θ|²)` is integrable over one period of the meridian plane. -/
theorem IsClassicalAxisymmetricSolutionOn.hasFiniteEnergy {F : AxisymmetricFields}
    {times : Set ℝ} (hF : IsClassicalAxisymmetricSolutionOn F times) {t : ℝ} (ht : t ∈ times) :
    F.HasFiniteEnergy t := by
  set φ : ℝ^2 → ℝ := fun q ↦ F.stream q t with hφdef
  have hφ : ContDiff ℝ 3 φ := hF.regularity.2.2 t ht
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hu : Continuous fun p ↦ F.swirl p t :=
    hF.regularity.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun p ↦ ⟨mem_univ _, ht⟩
  have hn (a b : ℝ) : ‖(WithLp.toLp 2 ![a, b] : ℝ^2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  -- bounds of `∇φ̃` and `u^θ` on the closed disk of radius `2`
  set K : Set (ℝ^2) := Metric.closedBall 0 2
  have hK : IsCompact K := isCompact_closedBall 0 2
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hφ1.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  have hmemK : ∀ p : ℝ^2, |p 0| ≤ 1 → |p 1| ≤ 1 → p ∈ K := by
    intro p h0 h1
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0' : p 0 ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 0), sq_abs (p 0)]
    have h1' : p 1 ^ 2 ≤ 1 := by nlinarith [abs_nonneg (p 1), sq_abs (p 1)]
    calc √(p 0 ^ 2 + p 1 ^ 2) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := Real.sqrt_sq (by norm_num)
  -- `φ̃(0, z) = 0`, so `|φ̃(r, z)| ≤ M₁ r` on the period
  have hlin : ∀ p : ℝ^2, 0 ≤ p 0 → p 0 ≤ 1 → |p 1| ≤ 1 → |φ p| ≤ M₁ * p 0 := by
    intro p h0 h1 h2
    set q : ℝ^2 := WithLp.toLp 2 ![0, p 1]
    have hq0 : φ q = 0 := hF.stream_boundary q t ht (Or.inr (by simp [q]))
    have hpq : ‖p - q‖ = p 0 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [q, Real.norm_eq_abs, sq_abs, Real.sqrt_sq h0]
    have hp : p ∈ K := hmemK p (by rw [abs_of_nonneg h0]; exact h1) h2
    have hqK : q ∈ K := hmemK q (by simp [q]) (by simpa [q] using h2)
    have := (convex_closedBall (0 : ℝ^2) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ (hφ1.differentiable (by norm_num)).differentiableAt) (fun x hx ↦ hM₁ x hx)
      hqK hp
    rw [hq0, sub_zero, hpq, Real.norm_eq_abs] at this
    exact this
  have hmeas : MeasurableSet (meridian ∩ {p : ℝ^2 | |p 1| ≤ 1}) := by
    have c0 : Measurable fun p : ℝ^2 ↦ p 0 := by fun_prop
    have c1 : Measurable fun p : ℝ^2 ↦ p 1 := by fun_prop
    have c2 : Measurable fun p : ℝ^2 ↦ |p 1| := continuous_abs.measurable.comp c1
    exact ((measurableSet_lt (measurable_const (a := (0 : ℝ))) c0).inter
      (measurableSet_lt c0 (measurable_const (a := (1 : ℝ))))).inter
      (measurableSet_le c2 (measurable_const (a := (1 : ℝ))))
  have hsub : meridian ∩ {p : ℝ^2 | |p 1| ≤ 1} ⊆ K := fun p hp ↦
    hmemK p (by rw [abs_of_pos hp.1.1]; exact hp.1.2.le) hp.2
  have hfin : volume (meridian ∩ {p : ℝ^2 | |p 1| ≤ 1}) < ∞ :=
    (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hfun : (fun p : ℝ^2 ↦ p 0 * (‖F.meridionalVelocity t p‖ ^ 2 + F.swirl p t ^ 2)) =
      fun p ↦ p 0 * ((∂[(1 : Fin 2)] φ) p ^ 2 + ((∂[(0 : Fin 2)] φ) p + φ p / p 0) ^ 2 +
        F.swirl p t ^ 2) := by
    funext p
    rw [AxisymmetricFields.meridionalVelocity, hn, neg_sq]
  have hd0 : Measurable (∂[(0 : Fin 2)] φ) := (hφ1.continuous_partialDeriv 0).measurable
  have hd1 : Measurable (∂[(1 : Fin 2)] φ) := (hφ1.continuous_partialDeriv 1).measurable
  have hφm : Measurable φ := hφ.continuous.measurable
  have hum : Measurable fun p ↦ F.swirl p t := hu.measurable
  have c0 : Measurable fun p : ℝ^2 ↦ p 0 := by fun_prop
  refine ⟨?_, HasFiniteIntegral.restrict_of_bounded (5 * M₁ ^ 2 + M₂ ^ 2) hfin ?_⟩
  · rw [hfun]
    exact (c0.mul (((hd1.pow_const 2).add ((hd0.add (hφm.div c0)).pow_const 2)).add
      (hum.pow_const 2))).aestronglyMeasurable
  · -- the density is at most `5 M₁² + M₂²` on the period
    refine ae_restrict_of_forall_mem hmeas fun p hp ↦ ?_
    obtain ⟨⟨h0, h1⟩, h2⟩ := hp
    have hpK : p ∈ K := hmemK p (by rw [abs_of_pos h0]; exact h1.le) h2
    have hb0 : |(∂[(0 : Fin 2)] φ) p| ≤ M₁ :=
      (PDE.norm_partialDeriv_le_norm_fderiv 0 φ p).trans (hM₁ p hpK)
    have hb1 : |(∂[(1 : Fin 2)] φ) p| ≤ M₁ :=
      (PDE.norm_partialDeriv_le_norm_fderiv 1 φ p).trans (hM₁ p hpK)
    have hbq : |φ p / p 0| ≤ M₁ := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      exact hlin p h0.le h1.le h2
    have hbu : |F.swirl p t| ≤ M₂ := by
      have := hM₂ p hpK
      rwa [Real.norm_eq_abs] at this
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans hb0
    have hsum : |(∂[(0 : Fin 2)] φ) p + φ p / p 0| ≤ 2 * M₁ :=
      (abs_add_le _ _).trans (by linarith)
    have e1 : (∂[(1 : Fin 2)] φ) p ^ 2 ≤ M₁ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have e2 : ((∂[(0 : Fin 2)] φ) p + φ p / p 0) ^ 2 ≤ (2 * M₁) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
    have e3 : F.swirl p t ^ 2 ≤ M₂ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbu 2
    rw [AxisymmetricFields.meridionalVelocity, hn, neg_sq, Real.norm_eq_abs, abs_mul,
      abs_of_pos h0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (∂[(1 : Fin 2)] φ) p ^ 2 +
        ((∂[(0 : Fin 2)] φ) p + φ p / p 0) ^ 2 + F.swirl p t ^ 2)]
    have hS : (∂[(1 : Fin 2)] φ) p ^ 2 + ((∂[(0 : Fin 2)] φ) p + φ p / p 0) ^ 2 +
        F.swirl p t ^ 2 ≤ 5 * M₁ ^ 2 + M₂ ^ 2 := by nlinarith
    calc p 0 * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ ≤ 5 * M₁ ^ 2 + M₂ ^ 2 := by rw [one_mul]; exact hS

end Euler.BoundaryBlowup
