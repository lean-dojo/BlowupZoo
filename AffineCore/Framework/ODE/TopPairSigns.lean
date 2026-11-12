/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Comparison
public import AffineCore.Framework.ODE.Sturm

/-!
# Signs of the newest layer through the steer

Sign control for the amplitude pair `Θ' = a Ω`, `Ω' = b Θ` of the newest layer when the coefficient
`b` may change sign. Up to the time `s` the pair is in the growing regime (`b ≥ 0`) and stays in the
negative quadrant. After `s`, with `cf a ≤ kf`, `|b| ≤ cf kf` and `kf (c - s) < π / 2`, the
amplitude `Θ` stays negative and the slope `Ω / Θ` is bounded below by `-cf tan (kf (t - s))`.

`top_pair_signs` and its uniform form `top_pair_signs'` serve the steer signs of the stage skeleton
(`AffineCore.Skeleton.Framework.StageAux.SteerSigns`).
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace ODE

/-- Signs through the steer: for `Θ' = a Ω`, `Ω' = b Θ` with `a > 0`, `b ≥ 0` on `(t₁, s)`, and
`cf a ≤ kf`, `|b| ≤ cf kf`, `kf (c - s) < π / 2` on `(s, c)`, starting from `Θ, Ω < 0`, we have
`Θ < 0` on `[t₁, c]`, `Ω < 0` on `[t₁, s]`, and `Ω t / Θ t ≥ -(cf tan (kf (t - s)))` on `[s, c]`. -/
theorem top_pair_signs {Θ Ω ac bc : ℝ → ℝ} {t₁ s c kf cf : ℝ} (hs1 : t₁ ≤ s) (hs2 : s ≤ c)
    (hΘc : ContinuousOn Θ (Icc t₁ c)) (hΩc : ContinuousOn Ω (Icc t₁ c))
    (hΘ : ∀ t ∈ Ioo t₁ c, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo t₁ c, HasDerivAt Ω (bc t * Θ t) t)
    (hac0 : ∀ t ∈ Ioo t₁ c, 0 < ac t) (hbr : ∀ t ∈ Ioo t₁ s, 0 ≤ bc t)
    (hkf : 0 < kf) (hcf : 0 < cf) (hlen : kf * (c - s) < Real.pi / 2)
    (hac : ∀ t ∈ Ioo s c, cf * ac t ≤ kf) (hbc : ∀ t ∈ Ioo s c, |bc t| ≤ cf * kf)
    (hΘ0 : Θ t₁ < 0) (hΩ0 : Ω t₁ < 0) :
    (∀ t ∈ Icc t₁ c, Θ t < 0) ∧ (∀ t ∈ Icc t₁ s, Ω t < 0) ∧
      ∀ t ∈ Icc s c, -(cf * Real.tan (kf * (t - s))) ≤ Ω t / Θ t := by
  have hsub1 : Icc t₁ s ⊆ Icc t₁ c := Icc_subset_Icc le_rfl hs2
  have hIoo1 : Ioo t₁ s ⊆ Ioo t₁ c := Ioo_subset_Ioo le_rfl hs2
  have h1 := quadrant_invariant_neg (hΘc.mono hsub1) (hΩc.mono hsub1)
    (fun t ht ↦ hΘ t (hIoo1 ht)) (fun t ht ↦ hΩ t (hIoo1 ht))
    (fun t ht ↦ hac0 t (hIoo1 ht)) hbr hΘ0 hΩ0
  have hΘs : Θ s < 0 := (h1 s ⟨hs1, le_rfl⟩).1
  have hΩs : Ω s ≤ 0 := (h1 s ⟨hs1, le_rfl⟩).2.le
  have hsub2 : Icc s c ⊆ Icc t₁ c := Icc_subset_Icc hs1 le_rfl
  have hIoo2 : Ioo s c ⊆ Ioo t₁ c := Ioo_subset_Ioo hs1 le_rfl
  have h2 := no_overturning hkf hcf hlen (hΘc.mono hsub2) (hΩc.mono hsub2)
    (fun t ht ↦ hΘ t (hIoo2 ht)) (fun t ht ↦ hΩ t (hIoo2 ht))
    (fun t ht ↦ hac0 t (hIoo2 ht)) hac hbc hΘs hΩs
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (h1 t ht).2, fun t ht ↦ (h2 t ht).2.1⟩
  rcases le_or_gt t s with hts | hts
  · exact (h1 t ⟨ht.1, hts⟩).1
  · exact (h2 t ⟨hts.le, ht.2⟩).1

/-- The signs of `top_pair_signs` in the form the steer leaves read them: `-Θ > 0` on `[t₁, c]`,
`Ω / Θ > 0` on `[t₁, s]`, and the uniform lower bound `Ω / Θ ≥ -(cf tan (kf (c - s)))` on
`[s, c]`. -/
theorem top_pair_signs' {Θ Ω ac bc : ℝ → ℝ} {t₁ s c kf cf : ℝ} (hs1 : t₁ ≤ s) (hs2 : s ≤ c)
    (hΘc : ContinuousOn Θ (Icc t₁ c)) (hΩc : ContinuousOn Ω (Icc t₁ c))
    (hΘ : ∀ t ∈ Ioo t₁ c, HasDerivAt Θ (ac t * Ω t) t)
    (hΩ : ∀ t ∈ Ioo t₁ c, HasDerivAt Ω (bc t * Θ t) t)
    (hac0 : ∀ t ∈ Ioo t₁ c, 0 < ac t) (hbr : ∀ t ∈ Ioo t₁ s, 0 ≤ bc t)
    (hkf : 0 < kf) (hcf : 0 < cf) (hlen : kf * (c - s) < Real.pi / 2)
    (hac : ∀ t ∈ Ioo s c, cf * ac t ≤ kf) (hbc : ∀ t ∈ Ioo s c, |bc t| ≤ cf * kf)
    (hΘ0 : Θ t₁ < 0) (hΩ0 : Ω t₁ < 0) :
    (∀ t ∈ Icc t₁ c, 0 < -Θ t) ∧ (∀ t ∈ Icc t₁ s, 0 < Ω t / Θ t) ∧
      ∀ t ∈ Icc s c, -(cf * Real.tan (kf * (c - s))) ≤ Ω t / Θ t := by
  obtain ⟨hT, hO, hS⟩ :=
    top_pair_signs hs1 hs2 hΘc hΩc hΘ hΩ hac0 hbr hkf hcf hlen hac hbc hΘ0 hΩ0
  refine ⟨fun t ht ↦ by linarith [hT t ht], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact div_pos_of_neg_of_neg (hO t ht) (hT t ⟨ht.1, ht.2.trans hs2⟩)
  · refine le_trans ?_ (hS t ht)
    have h0 : 0 ≤ kf * (t - s) := mul_nonneg hkf.le (by linarith [ht.1])
    have h1 : kf * (t - s) ≤ kf * (c - s) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hkf.le
    have htan : Real.tan (kf * (t - s)) ≤ Real.tan (kf * (c - s)) := by
      apply Real.strictMonoOn_tan.monotoneOn
      · exact ⟨by linarith [Real.pi_pos], by linarith⟩
      · exact ⟨by linarith [Real.pi_pos], hlen⟩
      · exact h1
    nlinarith

end ODE
end AffineCore
