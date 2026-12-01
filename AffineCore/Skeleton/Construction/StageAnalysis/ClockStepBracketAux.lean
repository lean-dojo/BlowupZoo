/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Stage1Basics
import AffineCore.Skeleton.Framework.StageAux.SteerAlong

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure

/-!
# The gradient scale brackets the landing amplitude

Helper of `ClockStepClosed.proof`. At the landing time of stage `m` the scale `σ_m`
is defined by `σ_m² = |G_below(m + 1)|`, the size of the whole core gradient. `csb_clock_bracket`
shows that this lies between the newest amplitude `A_m` and `(1 + k_clock εs) A_m`, so that the
newest layer carries almost all of the gradient.
-/

public section

noncomputable section

open Set BoussinesqBlowup

namespace AffineCore.Construction.StageAnalysis.ClockStepBracketAux

open AffineCore.StageAnalysis

/-- Clock bracket: if `σ_m² = |G_below(m + 1)|` at `t_b`, the ramps lie in `[0, 1]` with the newest
equal to one, the pair angles are ordered and below `π / 2`, and the older amplitudes sum to at most
`k_old εs A_m`, then `A_m ≤ σ_m² ≤ (1 + k_clock εs) A_m`, so `1 - k_clock εs ≤ A_m / σ_m² ≤ 1`. -/
theorem csb_clock_bracket (S : SkeletonReadout) (P : DesignParams) (L : StageLetters) (N1 εs : ℝ)
    (k : ℕ → ℕ) {m : ℕ} (hεs : 0 ≤ εs)
    (hσdef : S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) (S.tB m)‖)
    (hσ0 : 0 ≤ S.sigma m)
    (hramp : ∀ j : ℕ, j ≤ m → 0 ≤ S.ramp P N1 k j (S.tB m) ∧ S.ramp P N1 k j (S.tB m) ≤ 1)
    (hrampTop : S.ramp P N1 k m (S.tB m) = 1)
    (hk1 : ∀ i j : ℕ, i ≤ j → j ≤ m →
      0 ≤ S.thetaPair i j (S.tB m) ∧ S.thetaPair i j (S.tB m) ≤ S.thetaPair 0 m (S.tB m))
    (hθ0 : S.thetaPair 0 m (S.tB m) ≤ Real.pi / 2)
    (hAold0 : ∀ i : ℕ, i < m → 0 ≤ S.Aamp P N1 i (S.tB m))
    (hApos : 0 < S.Aamp P N1 m (S.tB m))
    (hk3 : ∑ i ∈ Finset.range m, S.Aamp P N1 i (S.tB m) ≤
      L.kOldAmp * εs * S.Aamp P N1 m (S.tB m))
    (hdom : L.kOldAmp ≤ L.kClock) :
    S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) (S.tB m)‖ ∧ 0 < S.sigma m ∧
      S.Aamp P N1 m (S.tB m) ≤ S.sigma m ^ 2 ∧
      S.sigma m ^ 2 ≤ (1 + L.kClock * εs) * S.Aamp P N1 m (S.tB m) ∧
      1 - L.kClock * εs ≤ S.Aamp P N1 m (S.tB m) / S.sigma m ^ 2 ∧
      S.Aamp P N1 m (S.tB m) / S.sigma m ^ 2 ≤ 1 := by
  set tb := S.tB m
  set A := S.Aamp P N1 m tb
  set c : ℕ → ℝ := fun j ↦ S.ramp P N1 k j tb * S.Aamp P N1 j tb
  set e : ℕ → R2 := fun j ↦ S.ehat j tb
  have hG : S.Gbelow P N1 k (m + 1) tb = -∑ j ∈ Finset.range (m + 1), c j • e j := rfl
  have hnormG : ‖S.Gbelow P N1 k (m + 1) tb‖ = ‖∑ j ∈ Finset.range (m + 1), c j • e j‖ := by
    rw [hG, norm_neg]
  have he1 : ∀ j, ‖e j‖ = 1 := fun j ↦ by
    change ‖S.ehat j tb‖ = 1
    rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt];
        exact Skeleton.StageAux.Stage1Basics.norm_unitAt _
  have hc0 : ∀ j, j < m → 0 ≤ c j := fun j hj ↦
    mul_nonneg (hramp j hj.le).1 (hAold0 j hj)
  have hcm : c m = A := by change S.ramp P N1 k m tb * S.Aamp P N1 m tb = A; rw [hrampTop, one_mul]
  have hupper : ‖∑ j ∈ Finset.range (m + 1), c j • e j‖ ≤
      ∑ j ∈ Finset.range m, S.Aamp P N1 j tb + A := by
    calc ‖∑ j ∈ Finset.range (m + 1), c j • e j‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖c j • e j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range m, ‖c j • e j‖ + ‖c m • e m‖ := Finset.sum_range_succ _ _
      _ ≤ ∑ j ∈ Finset.range m, S.Aamp P N1 j tb + A := by
          refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_) ?_
          · have hjm : j < m := Finset.mem_range.1 hj
            rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_nonneg (hc0 j hjm)]
            exact mul_le_of_le_one_left (hAold0 j hjm) (hramp j hjm.le).2
          · rw [norm_smul, he1, mul_one, Real.norm_eq_abs, hcm, abs_of_pos hApos]
  have hcos : ∀ j, j < m → 0 ≤ Real.cos (S.thetaPair j m tb) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hk1 j m hj.le le_rfl
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (h2.trans hθ0)
  have hinner_j : ∀ j, inner ℝ (c j • e j) (e m) = c j * Real.cos (S.thetaPair j m tb) := by
    intro j
    rw [real_inner_smul_left]
    change c j * inner ℝ (S.ehat j tb) (S.ehat m tb) = _
    rw [AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
        AffineCore.SkeletonReadout.ehat_eq_unitAt_tilt,
        Skeleton.StageAux.SteerAlong.inner_unitAt_unitAt]
    rfl
  have hlower : A ≤ ‖∑ j ∈ Finset.range (m + 1), c j • e j‖ := by
    have hproj : inner ℝ (∑ j ∈ Finset.range (m + 1), c j • e j) (e m) =
        ∑ j ∈ Finset.range m, c j * Real.cos (S.thetaPair j m tb) + A := by
      rw [sum_inner, Finset.sum_range_succ, Finset.sum_congr rfl fun j _ ↦ hinner_j j, hinner_j m,
        hcm]
      have : S.thetaPair m m tb = 0 := sub_self _
      rw [this, Real.cos_zero, mul_one]
    have hge : A ≤ inner ℝ (∑ j ∈ Finset.range (m + 1), c j • e j) (e m) := by
      rw [hproj]
      have : 0 ≤ ∑ j ∈ Finset.range m, c j * Real.cos (S.thetaPair j m tb) :=
        Finset.sum_nonneg fun j hj ↦
          mul_nonneg (hc0 j (Finset.mem_range.1 hj)) (hcos j (Finset.mem_range.1 hj))
      linarith
    have hcs := real_inner_le_norm (∑ j ∈ Finset.range (m + 1), c j • e j) (e m)
    rw [he1, mul_one] at hcs
    exact hge.trans hcs
  have hAσ : A ≤ S.sigma m ^ 2 := by rw [hσdef, hnormG]; exact hlower
  have hσA : S.sigma m ^ 2 ≤ (1 + L.kClock * εs) * A := by
    rw [hσdef, hnormG]
    refine hupper.trans ?_
    have h1 : ∑ j ∈ Finset.range m, S.Aamp P N1 j tb ≤ L.kClock * εs * A :=
      hk3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hεs) hApos.le)
    linarith
  have hσ2 : 0 < S.sigma m ^ 2 := hApos.trans_le hAσ
  have hσpos : 0 < S.sigma m := by
    rcases hσ0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hσ2; simp at hσ2
  refine ⟨hσdef, hσpos, hAσ, hσA, ?_, (div_le_one hσ2).2 hAσ⟩
  rw [le_div_iff₀ hσ2]
  have hx : 0 ≤ 1 + L.kClock * εs := by nlinarith
  nlinarith [hσA, hAσ, mul_nonneg hx hApos.le]

end AffineCore.Construction.StageAnalysis.ClockStepBracketAux
