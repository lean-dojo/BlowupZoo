/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Evolution.Semigroup.Duhamel.ForwardSmoothing
public import PDE.Analysis.Evolution.Semigroup.JointContinuity
public import PDE.Analysis.Normed.Operator.Compact.Averages

/-!
# A Duhamel integral of compact operators with an integrable bound is compact

## Motivation

Let `T` and `S₀` be strongly continuous semigroups with `T(t) - S₀(t) = ∫₀ᵗ T(t - s) F(s) ds`,
where `F(s) = B S₀(s)` for a perturbation `B`. If each `F(s)`, `s > 0`, is compact and
`‖F(s)‖ ≲ s^{-1/2}`, is the difference `T(t) - S₀(t)` compact? Hou, Wang and Yang
(arXiv:2509.25116v3, p. 17) use this step: "The Duhamel formula and the integrability of this
bound at `s = 0` show that `e^{tL_Ũ} - e^{tL₀}` is compact for every `t > 0`."

## The idea

The integrand is only strongly continuous in `s`, so the integral is not a limit of compact
operators in norm for free. Fix `θ ∈ (0, t)`. The integral over `[0, θ]` has norm at most
`2 c √θ`. On `[θ, t]`, `F(s) z = F(θ) S₀(s - θ) z`, so for `z` in the unit ball the values of
`F(s) z` lie in one compact set `Q₀`, the closure of the image of a ball under the compact
operator `F(θ)`. The map `(r, y) ↦ T(r) y` is jointly continuous, so the integrand takes its
values in the compact set `Q = {T(r) y : 0 ≤ r ≤ t, y ∈ Q₀}`, and the integral over `[θ, t]`
lies in `(t - θ)` times the closed convex hull of `Q`, which is compact. So the image of the unit
ball lies within `2 c √θ` of a compact set, for every `θ`.

## Main results

* `StronglyContinuousSemigroup.isCompactOperator_of_duhamel` (**all** strongly continuous
  semigroups `T`, `S₀` on a real Banach space, all families `F` with the four properties): the
  operator `z ↦ ∫₀ᵗ T(t - s) F(s) z ds` is compact.

## Relations

Uses `PDE.Analysis.isCompactOperator_of_forall_exists_dist_lt`,
`intervalIntegral_mem_smul_closedConvexHull` and
`StronglyContinuousSemigroup.continuous_apply`. PDEAtlas's
`NavierStokes.Selfsimilar.isCompactOperator_profileSemigroup_sub` proves compactness of the
profile evolution against the free one at time one by the same three steps, written out for
the profile; this is the argument for any pair of semigroups and any time. Used by
`NavierStokes.Nonuniqueness.Exact.isCompactOperator_linearizedSemigroup_sub`.

## What stays open

The bound `c s^{-1/2}` could be any function that is integrable at `0`; the paper needs this
one.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Pointwise

namespace PDE.Analysis.Evolution.StronglyContinuousSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A Duhamel integral of compact operators with the bound `c s^{-1/2}` is compact.** Let `T`
and `S₀` be strongly continuous semigroups on a real Banach space, `t > 0`, and `F(s)` bounded
operators with

* `F(θ + r) = F(θ) S₀(r)` for `θ > 0` and `r ≥ 0`,
* `F(θ)` compact for every `θ > 0`,
* `‖T(t - s) F(s) z‖ ≤ c s^{-1/2} ‖z‖` for `0 < s ≤ t`, and `s ↦ T(t - s) F(s) z` integrable on
  `[0, t]`.

Then every bounded operator `K` with `K z = ∫₀ᵗ T(t - s) F(s) z ds` is compact. With
`F(s) = B S₀(s)` this is the compactness of `T(t) - S₀(t)` for a perturbation `B` of the
generator. -/
theorem isCompactOperator_of_duhamel (T S₀ : StronglyContinuousSemigroup E)
    {F : ℝ → E →L[ℝ] E} {K : E →L[ℝ] E} {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c)
    (hK : ∀ z, K z = ∫ s in (0 : ℝ)..t, T (t - s).toNNReal (F s z))
    (hint : ∀ z, IntervalIntegrable (fun s ↦ T (t - s).toNNReal (F s z)) volume 0 t)
    (hbound : ∀ z s, 0 < s → s ≤ t →
      ‖T (t - s).toNNReal (F s z)‖ ≤ c * s ^ (-(1 / 2 : ℝ)) * ‖z‖)
    (hadd : ∀ θ r : ℝ, 0 < θ → 0 ≤ r → ∀ z, F (θ + r) z = F θ (S₀ r.toNNReal z))
    (hcomp : ∀ θ, 0 < θ → IsCompactOperator (F θ)) :
    IsCompactOperator K := by
  apply PDE.Analysis.isCompactOperator_of_forall_exists_dist_lt
  intro ε hε
  -- a time `θ` so small that the integral over `[0, θ]` is below `ε`
  obtain ⟨θ, hθ0, hθt, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < t ∧ 2 * c * Real.sqrt θ < ε := by
    have hη : 0 < ε / (2 * c + 1) := by positivity
    refine ⟨min (t / 2) ((ε / (2 * c + 1) / 2) ^ 2), by positivity,
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 : Real.sqrt (min (t / 2) ((ε / (2 * c + 1) / 2) ^ 2)) ≤ ε / (2 * c + 1) / 2 :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have h2 : c * (ε / (2 * c + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    calc 2 * c * Real.sqrt (min (t / 2) ((ε / (2 * c + 1) / 2) ^ 2))
        ≤ 2 * c * (ε / (2 * c + 1) / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = c * (ε / (2 * c + 1)) := by ring
      _ < ε := h2
  -- the compact set that holds the integrand on `(θ, t]`
  obtain ⟨M, hM0, hM⟩ := S₀.exists_norm_le_on_Icc t.toNNReal
  obtain ⟨Q₀, hQ₀, hFQ⟩ := (hcomp θ hθ0).image_closedBall_subset_compact M
  let Φ : ℝ≥0 × E → E := fun p ↦ T p.1 p.2
  have hQ : IsCompact (Φ '' (Icc (0 : ℝ≥0) t.toNNReal ×ˢ Q₀)) :=
    (isCompact_Icc.prod hQ₀).image T.continuous_apply
  have hmem : ∀ z ∈ ball (0 : E) 1, ∀ s ∈ Ioc θ t,
      T (t - s).toNNReal (F s z) ∈ Φ '' (Icc (0 : ℝ≥0) t.toNNReal ×ˢ Q₀) := by
    intro z hz s hs
    have hsθ : 0 ≤ s - θ := by linarith [hs.1]
    refine ⟨((t - s).toNNReal, F θ (S₀ (s - θ).toNNReal z)), ⟨⟨zero_le, ?_⟩, hFQ ⟨_, ?_, rfl⟩⟩, ?_⟩
    · exact Real.toNNReal_le_toNNReal (by linarith [hs.1, hθ0])
    · rw [mem_closedBall_zero_iff]
      have hr : (s - θ).toNNReal ∈ Icc (0 : ℝ≥0) t.toNNReal :=
        ⟨zero_le, Real.toNNReal_le_toNNReal (by linarith [hs.2, hθ0])⟩
      calc ‖S₀ (s - θ).toNNReal z‖ ≤ ‖S₀ (s - θ).toNNReal‖ * ‖z‖ :=
            (S₀ (s - θ).toNNReal).le_opNorm z
        _ ≤ M * 1 := mul_le_mul (hM _ hr) (mem_ball_zero_iff.mp hz).le (norm_nonneg _) hM0
        _ = M := mul_one _
    · change T (t - s).toNNReal (F θ (S₀ (s - θ).toNNReal z)) = T (t - s).toNNReal (F s z)
      rw [← hadd θ (s - θ) hθ0 hsθ, add_sub_cancel]
  refine ⟨(t - θ) • closedConvexHull ℝ (Φ '' (Icc (0 : ℝ≥0) t.toNNReal ×ˢ Q₀)),
    (PDE.Analysis.isCompact_closedConvexHull hQ).smul _, fun z hz ↦ ?_⟩
  have hint₁ : IntervalIntegrable (fun s ↦ T (t - s).toNNReal (F s z)) volume 0 θ :=
    (hint z).mono_set (by
      rw [uIcc_of_le hθ0.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc le_rfl hθt.le)
  have hint₂ : IntervalIntegrable (fun s ↦ T (t - s).toNNReal (F s z)) volume θ t :=
    (hint z).mono_set (by
      rw [uIcc_of_le hθt.le, uIcc_of_le ht.le]
      exact Icc_subset_Icc hθ0.le le_rfl)
  refine ⟨∫ s in θ..t, T (t - s).toNNReal (F s z),
    PDE.Analysis.intervalIntegral_mem_smul_closedConvexHull hθt hint₂ (hmem z hz), ?_⟩
  -- the distance is the integral over `[0, θ]`
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  rw [dist_eq_norm, hK z, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    add_sub_cancel_right]
  calc ‖∫ s in (0 : ℝ)..θ, T (t - s).toNNReal (F s z)‖
      ≤ ∫ s in (0 : ℝ)..θ, c * s ^ (-(1 / 2 : ℝ)) * ‖z‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hθ0.le
          (Eventually.of_forall fun s hs ↦ hbound z s hs.1 (hs.2.trans hθt.le))
          (((intervalIntegrable_rpow_neg_one_half 0 θ).const_mul c).mul_const _)
    _ = 2 * c * Real.sqrt θ * ‖z‖ := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_rpow_neg_one_half]
        ring
    _ ≤ 2 * c * Real.sqrt θ * 1 := mul_le_mul_of_nonneg_left hz1 (by positivity)
    _ < ε := by rwa [mul_one]

end PDE.Analysis.Evolution.StronglyContinuousSemigroup
