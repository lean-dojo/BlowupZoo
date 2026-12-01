/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan

public import BoussinesqBlowup.StageStep.NextStage.Bootstrap
import CAS.CEGA
public import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields

/-!
# Uniqueness of stage runs and the event count

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stageRun_unique_aux_slope`: Two descriptions of the crossing of the same run agree on its time
  and slope.
* `stageSystem_extend_aux_iterate`: An abstract iteration: if every good non-landed state either
  extends by `δ` or passes one of at most three events, and the time of non-landed states is
  bounded, some good state has landed.
* `stageSystem_extend_aux_ind_mono`: An indicator is monotone in its proposition.
* `stageSystem_extend_aux_ind_lt`: An indicator increases strictly from a false to a true
  proposition.
* `stageSystem_extend_aux_ind_le_one`: An indicator is at most `1`.
* `stageSystem_extend_aux_evCount_le`: The event count of a run (manoeuvre started, crossed, hump
  ended) is at most `3`.
* `stageSystem_extend_aux_exp_small`: `e^(5e-7) · 3.75 ≤ 3.8`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Two descriptions of the crossing of the same run agree on its time and slope. -/
theorem stageRun_unique_aux_slope {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (t₁ : ℝ)
    (hϖ : 0 < T'.varpiS k) (C : ℝ → ℝ) (sv' σv' sv : ℝ) (hpos' : 0 < sv')
    (hlt' : ∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1)
    (heq' : overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1)
    (hslope' : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv' (Iic sv') sv')
    (hC : ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t')
    (hX : Evolution.Tower.Crossed T' k sv) (hle : T'.ofSlow k sv ≤ t₁) :
    sv' = sv ∧ Evolution.Tower.CrossSlope T' k sv σv' := by
  have hslow : ∀ t', T'.slow k t' = T'.varpiS k * (t' - T'.manStart (k + 1)) := fun _ ↦ rfl
  have hofs : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    rw [hslow]; unfold TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hof0 : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := fun s hs ↦ by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have hofmono : Monotone (T'.ofSlow k) := fun a b hab ↦ by
    unfold TowerData.ofSlow; linarith [div_le_div_of_nonneg_right hab hϖ.le]
  have hCC : ∀ s, 0 ≤ s → s ≤ sv → C s = T'.childC k (T'.ofSlow k s) := fun s hs hsv ↦ by
    have := hC _ ⟨hof0 s hs, (hofmono hsv).trans hle⟩; rwa [hofs] at this
  have hsv : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have := hX.2.1 sv' ⟨hpos'.le, h⟩
      rw [← hCC sv' hpos'.le h.le, heq'] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := hlt' sv ⟨hX.1.le, h⟩
      rw [hCC sv hX.1.le le_rfl, hX.2.2] at this
      exact absurd this (lt_irrefl _)
  subst hsv
  refine ⟨rfl, ?_⟩
  have hzero : ∀ (ψ₀ C₀ s : ℝ), s ≤ 0 → overTilt ψ₀ (flatControl s) C₀ = 0 := by
    intro ψ₀ C₀ s hs
    have : flatStep s = 0 := by
      unfold flatStep
      rw [max_eq_right hs, min_eq_left zero_le_one, intervalIntegral.integral_same, zero_div]
    unfold overTilt flatControl
    rw [this, mul_zero, Real.tan_zero, mul_zero, zero_div]
  have hagree : ∀ s ∈ Iic sv',
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)) =
      overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) := by grind
  exact hslope'.congr (fun s hs ↦ hagree s hs) (hagree sv' self_mem_Iic)

/-- An abstract iteration: if every good non-landed state either extends by `δ` or passes one of at
most three events, and the time of non-landed states is bounded, some good state has landed. -/
theorem stageSystem_extend_aux_iterate {σ : Type*} (good landed : σ → Prop)
    (time : σ → ℝ) (cnt : σ → ℕ)
    (δ H t0 : ℝ) (hδ : 0 < δ) (hcnt : ∀ s, good s → cnt s ≤ 3)
    (hapr : ∀ s, good s → ¬ landed s → time s ≤ t0 + H)
    (hstep : ∀ s, good s → ¬ landed s → ∃ s', good s' ∧ cnt s ≤ cnt s' ∧
      (time s' = time s + δ ∨ (time s < time s' ∧ cnt s < cnt s')))
    (s₀ : σ) (h₀ : good s₀) (ht₀ : t0 ≤ time s₀) :
    ∃ s, good s ∧ landed s := by
  have key : ∀ n : ℕ, ∃ s, good s ∧ (landed s ∨ t0 + n * δ ≤ time s + δ * cnt s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨s₀, h₀, Or.inr ?_⟩
      have : (0 : ℝ) ≤ δ * cnt s₀ := by positivity
      push_cast; linarith
    | succ n ih =>
      obtain ⟨s, hs, hl | hV⟩ := ih
      · exact ⟨s, hs, Or.inl hl⟩
      · by_cases hl : landed s
        · exact ⟨s, hs, Or.inl hl⟩
        obtain ⟨s', hs', hc, hadv⟩ := hstep s hs hl
        refine ⟨s', hs', Or.inr ?_⟩
        have hc' : (cnt s : ℝ) ≤ cnt s' := by exact_mod_cast hc
        rcases hadv with h1 | ⟨h2, h3⟩
        · push_cast at hV ⊢
          nlinarith
        · have h3' : (cnt s : ℝ) + 1 ≤ cnt s' := by exact_mod_cast h3
          push_cast at hV ⊢
          nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((H + 3 * δ) / δ)
  obtain ⟨s, hs, hl | hV⟩ := key n
  · exact ⟨s, hs, hl⟩
  · by_contra hcon
    have hnl : ¬ landed s := fun h ↦ hcon ⟨s, hs, h⟩
    have h1 := hapr s hs hnl
    have h2 : (cnt s : ℝ) ≤ 3 := by exact_mod_cast hcnt s hs
    have h3 : H + 3 * δ < n * δ := by
      have := (div_lt_iff₀ hδ).mp hn
      linarith
    nlinarith

/-- An indicator is monotone in its proposition. -/
theorem stageSystem_extend_aux_ind_mono {p q : Prop} {dp : Decidable p}
    {dq : Decidable q} (h : p → q) :
    @ite ℕ p dp 1 0 ≤ @ite ℕ q dq 1 0 := by grind

/-- An indicator increases strictly from a false to a true proposition. -/
theorem stageSystem_extend_aux_ind_lt {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    (hp : ¬ p) (hq : q) :
    @ite ℕ p dp 1 0 < @ite ℕ q dq 1 0 := by simp [hp, hq]

/-- An indicator is at most `1`. -/
theorem stageSystem_extend_aux_ind_le_one {p : Prop} {dp : Decidable p} : @ite ℕ p dp 1 0 ≤ 1 := by
  split_ifs <;> simp

/-- The event count of a run (manoeuvre started, crossed, hump ended) is at most `3`. -/
theorem stageSystem_extend_aux_evCount_le {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (t : ℝ) :
    ((@ite ℕ (T'.manStart (k + 1) ≤ t) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t) (Classical.dec _) 1 0) +
      (@ite ℕ (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k (sv + c.D) ≤ t)
        (Classical.dec _) 1 0)) ≤
      3 := by
  have a := @stageSystem_extend_aux_ind_le_one (T'.manStart (k + 1) ≤ t) (Classical.dec _)
  have b := @stageSystem_extend_aux_ind_le_one (∃ sv,
      Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t)
      (Classical.dec _)
  have c' := @stageSystem_extend_aux_ind_le_one (∃ sv, Evolution.Tower.Crossed T' k sv ∧
      T'.ofSlow k (sv + c.D) ≤ t) (Classical.dec _)
  omega

/-- `e^(5e-7) · 3.75 ≤ 3.8`. -/
theorem stageSystem_extend_aux_exp_small : Real.exp (5e-7) * 3.75 ≤ 3.8 := by cega

end Tower
end BoussinesqBlowup
