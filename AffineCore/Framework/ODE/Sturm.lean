/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Framework.ODE.Hitting
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# No overturning of a layer

A Sturm-type comparison for the amplitude pair `Θ' = a Ω`, `Ω' = b Θ` on an interval where `b` may
have either sign but is small: `c a ≤ k`, `|b| ≤ c k` and `k (b - a) < π / 2`. Starting from `Θ < 0`
and `Ω ≤ 0`, the slope `Ω / Θ` solves a Riccati inequality whose solutions are compared with
`-c tan (k (t - a))`, which stays finite on the interval.

`no_overturning` concludes that `Θ` never changes sign and that the slope stays between
`-c tan (k (t - a))` and `Ω a / Θ a + c k (t - a)`. `slope_bounds_of_neg` is the same estimate on a
subinterval where `Θ < 0` is already known, together with an exponential lower bound on `-Θ`.
-/

public section

noncomputable section

open Set Filter Topology

namespace AffineCore
namespace ODE

/-- Slope bounds while `Θ < 0`: on `[a, r]` the slope `Ω / Θ` lies between `-(c tan (k (t - a)))`
and `Ω a / Θ a + c k (t - a)`, and `-Θ t ≥ -Θ a exp (-(k tan (k (b - a))) (t - a))`. The hypotheses
are those of `no_overturning` plus `Θ < 0` on `[a, r]`. -/
private theorem slope_bounds_of_neg {Θ Ω ac bc : ℝ → ℝ} {a b r k c : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hlen : k * (b - a) < Real.pi / 2) (hr : r ∈ Icc a b)
    (hΘc : ContinuousOn Θ (Icc a b)) (hΩc : ContinuousOn Ω (Icc a b))
    (hΘ : ∀ t ∈ Ioo a b, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo a b, HasDerivAt Ω (bc t * Θ t) t)
    (hac0 : ∀ t ∈ Ioo a b, 0 < ac t) (hac : ∀ t ∈ Ioo a b, c * ac t ≤ k)
    (hbc : ∀ t ∈ Ioo a b, |bc t| ≤ c * k)
    (hΩ0 : Ω a ≤ 0) (hneg : ∀ t ∈ Icc a r, Θ t < 0) :
    ∀ t ∈ Icc a r,
      -(c * Real.tan (k * (t - a))) ≤ Ω t / Θ t ∧
      Ω t / Θ t ≤ Ω a / Θ a + c * k * (t - a) ∧
      -Θ a * Real.exp (-(k * Real.tan (k * (b - a))) * (t - a)) ≤ -Θ t := by
  have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
  have hsubo : Ioo a r ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hr.2
  have hne : ∀ t ∈ Icc a r, Θ t ≠ 0 := fun t ht ↦ (hneg t ht).ne
  set u : ℝ → ℝ := fun t ↦ Ω t / Θ t with hu
  have huc : ContinuousOn u (Icc a r) := (hΩc.mono hsub).div (hΘc.mono hsub) hne
  have hud : ∀ t ∈ Ioo a r, HasDerivAt u (bc t - ac t * u t ^ 2) t := by
    intro t ht
    have hΘne := hne t (Ioo_subset_Icc_self ht)
    have h : HasDerivAt u ((bc t * Θ t * Θ t - Ω t * (ac t * Ω t)) / Θ t ^ 2) t :=
      (hΩ t (hsubo ht)).div (hΘ t (hsubo ht)) hΘne
    refine h.congr_deriv ?_
    simp only [hu]
    field_simp
  have hθ : ∀ t ∈ Icc a r, 0 ≤ k * (t - a) ∧ k * (t - a) < Real.pi / 2 := by
    intro t ht
    exact ⟨mul_nonneg hk.le (by linarith [ht.1]), by nlinarith [ht.2, hr.2]⟩
  have htan_nonneg : ∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / 2 → 0 ≤ Real.tan θ := by
    intro θ h1 h2
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos]))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2.le⟩)
  set α : ℝ → ℝ := fun t ↦ Real.arctan (u t / c) + k * (t - a) with hα
  have hαc : ContinuousOn α (Icc a r) := by fun_prop
  have hαd : ∀ t ∈ Ioo a r, HasDerivAt α
      (1 / (1 + (u t / c) ^ 2) * ((bc t - ac t * u t ^ 2) / c) + k) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ u s / c) ((bc t - ac t * u t ^ 2) / c) t := (hud t ht).div_const c
    have h2 := (Real.hasDerivAt_arctan (u t / c)).comp t h1
    have h3 : HasDerivAt (fun s ↦ k * (s - a)) (k * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul k
    exact (h2.add h3).congr_deriv (by ring)
  have hαmono : MonotoneOn α (Icc a r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a r) hαc
    · rw [interior_Icc]
      exact fun t ht ↦ (hαd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hαd t ht).deriv]
      have key : 1 / (1 + (u t / c) ^ 2) * ((bc t - ac t * u t ^ 2) / c) =
          c * (bc t - ac t * u t ^ 2) / (c ^ 2 + u t ^ 2) := by
        field_simp
      rw [key]
      have h1 : 0 ≤ c * (bc t + c * k) := by
        have := (abs_le.1 (hbc t (hsubo ht))).1
        exact mul_nonneg hc.le (by linarith)
      have h2 : 0 ≤ (k - c * ac t) * u t ^ 2 := by
        have := hac t (hsubo ht)
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have : c * (bc t - ac t * u t ^ 2) / (c ^ 2 + u t ^ 2) + k =
          (c * (bc t + c * k) + (k - c * ac t) * u t ^ 2) / (c ^ 2 + u t ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity
  have hα0 : 0 ≤ α a := by
    simp only [hα, sub_self, mul_zero, add_zero]
    have hu0 : 0 ≤ u a := by
      simp only [hu]
      exact div_nonneg_of_nonpos hΩ0 (hneg a ⟨le_rfl, hr.1⟩).le
    have := Real.arctan_strictMono.monotone (div_nonneg hu0 hc.le)
    rwa [Real.arctan_zero] at this
  have hlow : ∀ t ∈ Icc a r, -(c * Real.tan (k * (t - a))) ≤ u t := by
    intro t ht
    have h1 : -(k * (t - a)) ≤ Real.arctan (u t / c) := by
      have := hαmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
      simp only [hα] at this ⊢
      linarith
    obtain ⟨hθ0, hθ1⟩ := hθ t ht
    have h2 : Real.tan (-(k * (t - a))) ≤ Real.tan (Real.arctan (u t / c)) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
      · exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
      · exact h1
    rw [Real.tan_arctan, Real.tan_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    have h4 : c * (u t / c) = u t := by field_simp
    rw [h4] at h3
    linarith
  set β : ℝ → ℝ := fun t ↦ u t - c * k * (t - a) with hβ
  have hβc : ContinuousOn β (Icc a r) := by fun_prop
  have hβd : ∀ t ∈ Ioo a r, HasDerivAt β (bc t - ac t * u t ^ 2 - c * k) t := by
    intro t ht
    have h3 : HasDerivAt (fun s ↦ c * k * (s - a)) (c * k * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul (c * k)
    exact ((hud t ht).sub h3).congr_deriv (by ring)
  have hβanti : AntitoneOn β (Icc a r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a r) hβc
    · rw [interior_Icc]
      exact fun t ht ↦ (hβd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hβd t ht).deriv]
      have h1 := (abs_le.1 (hbc t (hsubo ht))).2
      have h2 : 0 ≤ ac t * u t ^ 2 := mul_nonneg (hac0 t (hsubo ht)).le (sq_nonneg _)
      linarith
  have hup : ∀ t ∈ Icc a r, u t ≤ u a + c * k * (t - a) := by
    intro t ht
    have := hβanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [hβ] at this
    linarith
  set B : ℝ := k * Real.tan (k * (b - a)) with hB
  have hlogderiv : ∀ t ∈ Ioo a r, -B ≤ ac t * u t := by
    intro t ht
    obtain ⟨hθ0, hθ1⟩ := hθ t (Ioo_subset_Icc_self ht)
    have htan0 : 0 ≤ Real.tan (k * (t - a)) := htan_nonneg _ hθ0 hθ1
    have htanle : Real.tan (k * (t - a)) ≤ Real.tan (k * (b - a)) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
      · exact ⟨by nlinarith [Real.pi_pos, hr.1, hr.2], hlen⟩
      · nlinarith [ht.2, hr.2]
    have h1 := hlow t (Ioo_subset_Icc_self ht)
    have h2 : ac t * -(c * Real.tan (k * (t - a))) ≤ ac t * u t :=
      mul_le_mul_of_nonneg_left h1 (hac0 t (hsubo ht)).le
    have h3 : c * ac t * Real.tan (k * (t - a)) ≤ k * Real.tan (k * (b - a)) := by
      calc c * ac t * Real.tan (k * (t - a)) ≤ k * Real.tan (k * (t - a)) :=
            mul_le_mul_of_nonneg_right (hac t (hsubo ht)) htan0
        _ ≤ k * Real.tan (k * (b - a)) := mul_le_mul_of_nonneg_left htanle hk.le
    simp only [hB]
    nlinarith
  set F : ℝ → ℝ := fun t ↦ -Θ t * Real.exp (B * (t - a)) with hF
  have hFc : ContinuousOn F (Icc a r) := by
    apply ContinuousOn.mul (hΘc.mono hsub).neg
    fun_prop
  have hFd : ∀ t ∈ Ioo a r, HasDerivAt F
      (-(ac t * Ω t) * Real.exp (B * (t - a)) + -Θ t * (Real.exp (B * (t - a)) * (B * 1))) t := by
    intro t ht
    have h1 := (hΘ t (hsubo ht)).neg
    have h2 : HasDerivAt (fun s ↦ B * (s - a)) (B * 1) t :=
      ((hasDerivAt_id t).sub_const a).const_mul B
    have h3 := (Real.hasDerivAt_exp (B * (t - a))).comp t h2
    exact h1.mul h3
  have hFmono : MonotoneOn F (Icc a r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a r) hFc
    · rw [interior_Icc]
      exact fun t ht ↦ (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hFd t ht).deriv]
      have hΘneg := hneg t (Ioo_subset_Icc_self ht)
      have hΘne := hne t (Ioo_subset_Icc_self ht)
      have hexp : 0 < Real.exp (B * (t - a)) := Real.exp_pos _
      have key : -(ac t * Ω t) = (ac t * u t) * (-Θ t) := by grind
      rw [key]
      have h1 : 0 ≤ (ac t * u t + B) * (-Θ t) :=
        mul_nonneg (by linarith [hlogderiv t ht]) (by linarith)
      nlinarith
  have hfloor : ∀ t ∈ Icc a r, -Θ a * Real.exp (-B * (t - a)) ≤ -Θ t := by
    intro t ht
    have h1 := hFmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simp only [hF, sub_self, mul_zero, Real.exp_zero, mul_one] at h1
    have hexp : 0 < Real.exp (B * (t - a)) := Real.exp_pos _
    have h2 : -Θ a * Real.exp (-B * (t - a)) = (-Θ a) / Real.exp (B * (t - a)) := by
      rw [show -B * (t - a) = -(B * (t - a)) by ring, Real.exp_neg, div_eq_mul_inv]
    rw [h2, div_le_iff₀ hexp]
    exact h1
  intro t ht
  exact ⟨hlow t ht, hup t ht, by simpa [hB, neg_mul] using hfloor t ht⟩

/-- No overturning: for `Θ' = a Ω`, `Ω' = b Θ` with `0 < a`, `c a ≤ k`, `|b| ≤ c k` and
`k (b - a) < π / 2`, starting from `Θ < 0` and `Ω ≤ 0`, the amplitude `Θ` stays negative on all of
`[a, b]`, and `Ω / Θ` stays between `-(c tan (k (t - a)))` and `Ω a / Θ a + c k (t - a)`. -/
theorem no_overturning {Θ Ω ac bc : ℝ → ℝ} {a b k c : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hlen : k * (b - a) < Real.pi / 2)
    (hΘc : ContinuousOn Θ (Icc a b)) (hΩc : ContinuousOn Ω (Icc a b))
    (hΘ : ∀ t ∈ Ioo a b, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo a b, HasDerivAt Ω (bc t * Θ t) t)
    (hac0 : ∀ t ∈ Ioo a b, 0 < ac t) (hac : ∀ t ∈ Ioo a b, c * ac t ≤ k)
    (hbc : ∀ t ∈ Ioo a b, |bc t| ≤ c * k)
    (hΘ0 : Θ a < 0) (hΩ0 : Ω a ≤ 0) :
    ∀ t ∈ Icc a b, Θ t < 0 ∧
      -(c * Real.tan (k * (t - a))) ≤ Ω t / Θ t ∧
      Ω t / Θ t ≤ Ω a / Θ a + c * k * (t - a) := by
  set m : ℝ := -Θ a * Real.exp (-(k * Real.tan (k * (b - a))) * (b - a)) with hm
  have hmpos : 0 < m := mul_pos (by linarith) (Real.exp_pos _)
  have hnegall : ∀ s ∈ Icc a b, Θ s < 0 := by
    intro s hs
    by_contra hbad
    push Not at hbad
    obtain ⟨hrmem, hreq, hbefore⟩ :=
      hitTime_spec (P := Θ) (c := 0) hs.1 (hΘc.mono (Icc_subset_Icc le_rfl hs.2)) hΘ0 hbad
    set r := hitTime Θ 0 a s
    have hr : r ∈ Icc a b := ⟨hrmem.1.le, hrmem.2.trans hs.2⟩
    have hfloor : ∀ t ∈ Ico a r, m ≤ -Θ t := by
      intro t ht
      have hr' : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans hr.2⟩
      have hneg : ∀ w ∈ Icc a t, Θ w < 0 := fun w hw ↦ hbefore w ⟨hw.1, lt_of_le_of_lt hw.2 ht.2⟩
      obtain ⟨_, _, h3⟩ := slope_bounds_of_neg hk hc hlen hr' hΘc hΩc hΘ hΩ hac0 hac hbc hΩ0 hneg t
        ⟨ht.1, le_rfl⟩
      refine le_trans ?_ h3
      simp only [hm]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply Real.exp_le_exp.2
      have hB : 0 ≤ k * Real.tan (k * (b - a)) := by
        apply mul_nonneg hk.le
        rw [Real.tan_eq_sin_div_cos]
        have h0 : 0 ≤ k * (b - a) := mul_nonneg hk.le (by linarith [hr.1, hr.2])
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]))
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hlen.le⟩)
      nlinarith [hr'.2, ht.1]
    have : (𝓝[Ico a r] r).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hrmem.1.ne]
      exact ⟨hrmem.1.le, le_rfl⟩
    have hsub : Ico a r ⊆ Icc a b := Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hr.2)
    have hlim : Tendsto (fun t ↦ -Θ t) (𝓝[Ico a r] r) (𝓝 (-Θ r)) :=
      ((hΘc.neg r hr).mono hsub).tendsto
    have hle : m ≤ -Θ r :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hfloor)
    rw [hreq] at hle
    linarith
  intro t ht
  rcases le_or_gt a b with h01 | h01
  · obtain ⟨h1, h2, _⟩ := slope_bounds_of_neg hk hc hlen ⟨h01, le_rfl⟩ hΘc hΩc hΘ hΩ
        hac0 hac hbc hΩ0
      hnegall t ht
    exact ⟨hnegall t ht, h1, h2⟩
  · exact absurd (ht.1.trans ht.2) (not_le.2 h01)

end ODE
end AffineCore
