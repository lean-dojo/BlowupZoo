/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff
public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
public import PDE.Analysis.Integration.WeightedEnergyLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PDE.FDeriv.Laplacian.Congruence
import PDE.FDeriv.Laplacian.Product
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support

/-!
# The limit of an energy estimate tested with a cutoff times a solution that is not smooth

## Motivation

An energy estimate tested with `χ_R` times a solution has, besides `∫ χ_R f₀`, terms with one
derivative of the cutoff. Do they vanish as `R → ∞` when the solution is not smooth, so that
the weighted energy identity is not available? Hou, Wang and Yang write "we take inner products
of (2.17) with `χ_R φ_L U_near`, where the cutoff radius `R` is much larger than `L`, and we
get the following estimates as we take `R → ∞`" (arXiv:2509.25116v3, p. 13).

## The idea

Near a fixed point the cutoff `χ_R` is identically one as soon as `R` is large, so the
integrand is eventually `f₀` there. The terms are dominated uniformly in `R ≥ 1`: the
derivatives of `χ_R` are `O(1/R)`, and where `∇χ_R ≠ 0` one has `|x| ≤ 2R`, so `|x·∇χ_R|` is
bounded. Dominated convergence gives the limit.

## Main results

* `tendsto_integral_radialCutoff_mul_add` (all integrable `f₀`, `f₁`, `r₁, …, rₙ`):
  `∫ (χ_R f₀ + (x·∇χ_R) f₁ + Σⱼ ∂ⱼχ_R rⱼ) → ∫ f₀` along `R = k + 1`.

## Relations

This module is staged for `PDE.Analysis.Integration.WeightedEnergyLimit` of PDEAtlas, which it
imports: that module has the limit for smooth fields
(`tendsto_integral_radialCutoff_mul_similarityPairing`,
`integral_energyDensity_le_of_forall_radialCutoff`) and
`PDE.Analysis.tendsto_integral_radialCutoff_mul`, `∫ χ_R f → ∫ f`. The latter is the case of
`tendsto_integral_radialCutoff_mul_add` without derivative terms; the `example` at the end of
this module proves it that way. Uses `exists_norm_fderiv_radialCutoff_le` of that module and
`SobolevSpace.Approximation.exists_abs_partialDeriv_radialCutoff_le`.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace.Approximation
open scoped InnerProductSpace Topology

namespace PDE.Analysis

variable {n : ℕ}

/-- **The cutoffs exhaust an integral, with the errors of their derivatives.** For integrable
`f₀`, `f₁` and `r₁, …, rₙ`, along `R = k + 1`,

`∫ (χ_R f₀ + (x·∇χ_R) f₁ + Σⱼ ∂ⱼχ_R rⱼ) → ∫ f₀`.

The derivatives of `χ_R` vanish on the ball of radius `R`, `|∇χ_R| ≤ B/R` and `|x·∇χ_R| ≤ 2B`,
so the integrands are dominated by `|f₀| + 2B |f₁| + B Σⱼ |rⱼ|`. These are the error terms of
an energy estimate that tests with `χ_R` times the solution. -/
theorem tendsto_integral_radialCutoff_mul_add {f₀ f₁ : ℝ^n → ℝ} {r : Fin n → ℝ^n → ℝ}
    (hf₀ : Integrable f₀) (hf₁ : Integrable f₁) (hr : ∀ j, Integrable (r j)) :
    Tendsto (fun k : ℕ ↦ ∫ x, (radialCutoff ((k : ℝ) + 1) x * f₀ x +
      fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x x * f₁ x +
      ∑ j, ∂[j] (radialCutoff ((k : ℝ) + 1)) x * r j x)) atTop (𝓝 (∫ x, f₀ x)) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_fderiv_radialCutoff_le n
  have hRpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ by positivity
  have hχ1 : ∀ k : ℕ, ContDiff ℝ 1 (radialCutoff (n := n) ((k : ℝ) + 1)) := fun k ↦
    (radialCutoff_contDiff _).of_le (by simp)
  -- The bounds of the cutoff and of its derivatives, uniform in `k`.
  have hD : ∀ (k : ℕ) (x : ℝ^n), ‖fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x‖ ≤ B := fun k x ↦
    (hB _ (hRpos k) x).trans (mul_le_of_le_one_right hB0
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  have hDx : ∀ (k : ℕ) (x : ℝ^n), |fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x x| ≤ 2 * B :=
    fun k x ↦ by
      refine ((fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x).le_opNorm x).trans ?_
      by_cases hxR : ‖x‖ ≤ 2 * ((k : ℝ) + 1)
      · calc ‖fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x‖ * ‖x‖
            ≤ B * ((k : ℝ) + 1)⁻¹ * (2 * ((k : ℝ) + 1)) :=
              mul_le_mul (hB _ (hRpos k) x) hxR (norm_nonneg x)
                (mul_nonneg hB0 (inv_nonneg.mpr (hRpos k).le))
          _ = 2 * B := by
              have hne : (k : ℝ) + 1 ≠ 0 := (hRpos k).ne'
              field_simp
      · have hnot : x ∉ tsupport (radialCutoff (n := n) ((k : ℝ) + 1)) := fun h ↦ hxR (by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            tsupport_radialCutoff_subset (hRpos k) h)
        rw [fderiv_of_notMem_tsupport ℝ hnot, norm_zero, zero_mul]
        positivity
  have hDj : ∀ (k : ℕ) (j : Fin n) (x : ℝ^n), |∂[j] (radialCutoff ((k : ℝ) + 1)) x| ≤ B :=
    fun k j x ↦ ((Real.norm_eq_abs _).ge.trans (norm_partialDeriv_le_norm_fderiv j _ x)).trans
      (hD k x)
  have hχb : ∀ (k : ℕ) (x : ℝ^n), ‖radialCutoff ((k : ℝ) + 1) x‖ ≤ 1 := fun k x ↦ by
    obtain ⟨h0, h1⟩ := radialCutoff_mem_Icc (n := n) ((k : ℝ) + 1) x
    rw [Real.norm_of_nonneg h0]
    exact h1
  -- The three kinds of terms are integrable.
  have i₀ : ∀ k : ℕ, Integrable fun x ↦ radialCutoff ((k : ℝ) + 1) x * f₀ x := fun k ↦
    hf₀.bdd_mul (c := 1) (radialCutoff_contDiff _).continuous.aestronglyMeasurable
      (.of_forall (hχb k))
  have i₁ : ∀ k : ℕ, Integrable fun x ↦ fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x x * f₁ x :=
    fun k ↦ hf₁.bdd_mul (c := 2 * B)
      (((hχ1 k).continuous_fderiv one_ne_zero).clm_apply continuous_id).aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_eq_abs _).le.trans (hDx k x))
  have i₂ : ∀ (k : ℕ) (j : Fin n),
      Integrable fun x ↦ ∂[j] (radialCutoff ((k : ℝ) + 1)) x * r j x := fun k j ↦
    (hr j).bdd_mul (c := B) ((hχ1 k).continuous_partialDeriv j).aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_eq_abs _).le.trans (hDj k j x))
  have hint : ∀ k : ℕ, Integrable fun x ↦ radialCutoff ((k : ℝ) + 1) x * f₀ x +
      fderiv ℝ (radialCutoff ((k : ℝ) + 1)) x x * f₁ x +
      ∑ j, ∂[j] (radialCutoff ((k : ℝ) + 1)) x * r j x := fun k ↦
    ((i₀ k).add (i₁ k)).add (integrable_finsetSum _ fun j _ ↦ i₂ k j)
  have hdom : Integrable fun x ↦ ‖f₀ x‖ + 2 * B * ‖f₁ x‖ + ∑ j, B * ‖r j x‖ :=
    (hf₀.norm.add (hf₁.norm.const_mul _)).add
      (integrable_finsetSum _ fun j _ ↦ (hr j).norm.const_mul _)
  refine tendsto_integral_of_dominated_convergence _ (fun k ↦ (hint k).aestronglyMeasurable)
    hdom (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb k x)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hDx k x) (norm_nonneg _)
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hDj k j x) (norm_nonneg _)
  · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hx : ‖x‖ < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    simp only [radialCutoff_eq_one (hRpos k) hx.le, PDE.fderiv_apply_eq_sum_partialDeriv_mul,
      partialDeriv_radialCutoff_eq_zero _ (hRpos k) (Or.inl hx), zero_mul, one_mul,
      Finset.sum_const_zero, add_zero]

/-- `PDE.Analysis.tendsto_integral_radialCutoff_mul`, the statement `∫ χ_R f → ∫ f` for an
integrable `f`, is `tendsto_integral_radialCutoff_mul_add` without the derivative terms. -/
example {f : ℝ^n → ℝ} (hf : Integrable f) :
    Tendsto (fun k : ℕ ↦ ∫ x, radialCutoff ((k : ℝ) + 1) x * f x) atTop (𝓝 (∫ x, f x)) := by
  simpa only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero] using
    tendsto_integral_radialCutoff_mul_add hf (integrable_zero (ℝ^n) ℝ volume)
      (r := fun _ _ ↦ 0) (fun _ ↦ integrable_zero (ℝ^n) ℝ volume)

end PDE.Analysis
