/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RawCongr
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Evolution.MemberRuns.SolvesStage

/-!
# Two members of the family

Compares two members of the family. `members_agree_preCrossing` shows that two members are the same
tower up to the crossing, and `members_close_overTilt` bounds their distance after it by a constant
times the difference of the hump lengths. `window_join` shows that the layers below the newest one
do not see that layer during the window, through the merge `lowerMerge` of states that agree below
the newest layer (`LowerEq`, `G_lower_congr`). The tower equation for the history of a stage run is
in `BoussinesqBlowup.Evolution.MemberRuns.HistoryFields` and
`BoussinesqBlowup.Evolution.MemberRuns.SolvesStage`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer

/-- From `T.t k` on, the child coefficient of the run is `psi0 (k + 1)` times `Cof` with unit
amplitude, the ratio `(ξ · η) / (ξ^⊥ · η)` of the child and parent frequencies of the history. -/
private theorem members_agree_aux_childC {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera t : ℝ)
    (ht : T.t k ≤ t) (hmono : T.tIn k ≤ T.t k) :
    T'.childC k t = T'.psi0 (k + 1) * Cof (frameOf T k βnext Tera) 1
      (historyOf T T' k βnext Tera t) := by
  obtain ⟨-, -, -, h⟩ := historyOf_reads T T' k βnext Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht) (hmono.trans ht)
  rw [← h]; unfold Cof; ring

/-- Two runs that agree with `T` up to layer `k` and have equal histories at time `t` have equal
`Agrad k t`. -/
theorem members_agree_aux_Agrad {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera t : ℝ)
    (hA₁ : T.AgreesUpTo T₁ k) (hA₂ : T.AgreesUpTo T₂ k) (ht : T.t k ≤ t) (hmono : T.tIn k ≤ T.t k)
    (hZ : historyOf T T₁ k βnext Tera t = historyOf T T₂ k βnext Tera t) :
      T₁.Agrad k t = T₂.Agrad k t := by
  obtain ⟨-, hp₁, -, -⟩ := historyOf_reads T T₁ k βnext Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht) (hmono.trans ht)
  obtain ⟨-, hp₂, -, -⟩ := historyOf_reads T T₂ k βnext Tera t
    (by change T.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht) (hmono.trans ht)
  have hxiN : T₁.xiN k t = T₂.xiN k t := by rw [← hp₁, ← hp₂, hZ]
  have hbase : T₁.base = T₂.base := by rw [hA₁.base, hA₂.base]
  have hP : ∀ m, m ≤ k → T₁.P m = T₂.P m := fun m hm ↦ by
    rw [(hA₁.params m hm).1, (hA₂.params m hm).1]
  have hN : ∀ m, m ≤ k → T₁.N m = T₂.N m := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [hbase]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hP m hm]
  have hxi : T₁.xi k t = T₂.xi k t := by unfold Tower.TowerData.xi; rw [hN k le_rfl, hxiN]
  unfold Tower.TowerData.Agrad
  rw [hxi]
  congr 2
  unfold Tower.TowerData.Theta
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [hbase]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have htIn₁ : T₁.tIn (k' + 1) = T.tIn (k' + 1) := by
      change T₁.t (k' + 1 - 1) = T.t (k' + 1 - 1); exact (hA₁.times _ (by omega)).1
    have htIn₂ : T₂.tIn (k' + 1) = T.tIn (k' + 1) := by
      change T₂.t (k' + 1 - 1) = T.t (k' + 1 - 1); exact (hA₂.times _ (by omega)).1
    have hmax : max t (T.tIn (k' + 1)) = t := max_eq_left (hmono.trans ht)
    have hg : T₁.growth (k' + 1) t = T₂.growth (k' + 1) t := by
      unfold Tower.TowerData.growth
      have e := congrArg (fun z : E (frameOf T (k' + 1) βnext Tera) ↦
          (z.2.2 ⟨k', by change k' < k' + 1 + 1; omega⟩).2.2) hZ
      simp only at e
      have e' : T₁.Rhat (k' + 1) (max t (T.tIn (k' + 1))) (T.tIn (k' + 1)) =
          T₂.Rhat (k' + 1) (max t (T.tIn (k' + 1))) (T.tIn (k' + 1)) := e
      rw [hmax] at e'
      rw [htIn₁, htIn₂, e']
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Tower.TowerData.ramp
    rw [Nat.add_sub_cancel, hN k' (by omega), htIn₁, htIn₂, hP (k' + 1) le_rfl, hg]

/-- Two partial runs whose histories agree at the manoeuvre start have the same `psi0 (k + 1)` and
the same slow clock rate `varpiS k`. -/
private theorem members_agree_aux_psi0 {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext Tera : ℝ)
    (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    (h₁ : Tower.IsPartialRun T T₁ k c₁ βnext t₁) (h₂ : Tower.IsPartialRun T T₂ k c₂ βnext t₂)
    (hmono : T.tIn k ≤ T.t k)
    (hms : T₁.manStart (k + 1) = T₂.manStart (k + 1)) (hle₁ : T₁.manStart (k + 1) ≤ t₁)
    (hle₂ : T₂.manStart (k + 1) ≤ t₂)
    (hZ : historyOf T T₁ k βnext Tera (T₁.manStart (k + 1)) =
      historyOf T T₂ k βnext Tera (T₁.manStart (k + 1))) :
    T₁.psi0 (k + 1) = T₂.psi0 (k + 1) ∧ T₁.varpiS k = T₂.varpiS k := by
  obtain ⟨hA₁, -, hst₁, -, htm₁, -, -, -, -, -, -, -, hman₁, -⟩ := h₁
  obtain ⟨hA₂, -, hst₂, -, -, -, -, -, -, -, -, -, hman₂, -⟩ := h₂
  have hAg : T₁.Agrad k (T₁.manStart (k + 1)) = T₂.Agrad k (T₂.manStart (k + 1)) := by
    rw [← hms]; exact members_agree_aux_Agrad T T₁ T₂ k βnext Tera _ hA₁ hA₂ htm₁.le hmono hZ
  have ha : (T₁.P (k + 1)).aPrev = (T₂.P (k + 1)).aPrev := by
    rw [(hman₁ hle₁).1, (hman₂ hle₂).1]; unfold Tower.TowerData.frakAman; rw [hAg]
  have hψ : T₁.psi0 (k + 1) = T₂.psi0 (k + 1) := by
    change (T₁.P (k + 1)).psi0 = (T₂.P (k + 1)).psi0
    unfold LayerParams.psi0; rw [hst₁, hst₂, ha]
  refine ⟨hψ, ?_⟩
  unfold Tower.TowerData.varpiS; rw [hψ, hAg]

/-- Two partial runs whose histories agree on `[0, τ]`, with `T.t k ≤ τ` and the same manoeuvre
start if either has started by `τ`, satisfy `Tower.RunsAgreeUpTo T₁ T₂ k τ`. -/
theorem members_agree_aux_agree {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ) (Γ : StepConsts k)
    (h₁ : Tower.IsPartialRun T T₁ k c₁ βnext t₁) (hB₁ : T₁.BaseOK)
    (hΓ₁ : StepFactsCore T T₁ k βnext c₁ t₁ Γ)
    (h₂ : Tower.IsPartialRun T T₂ k c₂ βnext t₂) (hB₂ : T₂.BaseOK)
    (hΓ₂ : StepFactsCore T T₂ k βnext c₂ t₂ Γ)
    (τ : ℝ) (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂) (htk : T.t k ≤ τ)
    (hZ : ∀ s ∈ Icc 0 τ, historyOf T T₁ k βnext Γ.box.Tera s = historyOf T T₂ k βnext Γ.box.Tera s)
    (hms : T₁.manStart (k + 1) ≤ τ ∨ T₂.manStart (k + 1) ≤ τ →
      T₁.manStart (k + 1) = T₂.manStart (k + 1)) :
    Tower.RunsAgreeUpTo T₁ T₂ k τ := by
  have hmem₁ : ∀ s ∈ Icc 0 t₁, historyOf T T₁ k βnext Γ.box.Tera s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
        fun s hs ↦ hΓ₁.mem s hs (mem_closedBall_self hΓ₁.r_pos.le)
  have hmem₂ : ∀ s ∈ Icc 0 t₂, historyOf T T₂ k βnext Γ.box.Tera s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ :=
        fun s hs ↦ hΓ₂.mem s hs (mem_closedBall_self hΓ₂.r_pos.le)
  have hT₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have hT₂ : t₂ ≤ Γ.box.Tera := by linarith [hΓ₂.room, hΓ₂.r_pos]
  have fields₁ := run_solvesStage_aux_fields T T₁ k βnext Γ.box.Tera c₁ t₁ Γ.R Γ.γ Γ.c Γ.r₀ h₁
      hB₁ hΓ₁.frameOK hT₁
    hΓ₁.tk_nonneg hΓ₁.cont hmem₁ hΓ₁.histOK
  have fields₂ := run_solvesStage_aux_fields T T₂ k βnext Γ.box.Tera c₂ t₂ Γ.R Γ.γ Γ.c Γ.r₀ h₂
      hB₂ hΓ₂.frameOK hT₂
    hΓ₂.tk_nonneg hΓ₂.cont hmem₂ hΓ₂.histOK
  have hFOK := hΓ₁.frameOK
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T.tIn j := fun j hj ↦ by
    have := (hFOK.tIn_mem j hj).1; rw [hFtIn j hj] at this; exact this
  have hcg := tower_layers_reg_aux_congr (frameOf T k βnext Γ.box.Tera) κ Pr τ
      (historyOf T T₂ k βnext Γ.box.Tera)
    (historyOf T T₁ k βnext Γ.box.Tera) hZ (fun m hm ↦ (hFOK.tIn_mem m hm).1) hFOK.tIn_mono
    (fun n hn ↦ by rw [hFtIn n hn]; exact (htInk n hn).trans htk)
  obtain ⟨hA₁, hβ₁, -, _, -, -, -, -, -, -, -, hkin₁, -, hlay₁⟩ := h₁
  obtain ⟨hA₂, hβ₂, -, _, -, -, -, -, -, -, -, hkin₂, -, hlay₂⟩ := h₂
  have htI₁ : ∀ m, m ≤ k + 1 → T₁.tIn m = T.tIn m := fun m hm ↦ by
    change T₁.t (m - 1) = T.t (m - 1); exact (hA₁.times (m - 1) (by omega)).1
  have htI₂ : ∀ m, m ≤ k + 1 → T₂.tIn m = T.tIn m := fun m hm ↦ by
    change T₂.t (m - 1) = T.t (m - 1); exact (hA₂.times (m - 1) (by omega)).1
  refine ⟨fun t' ht' ↦ ?_, fun m hm t' ht' x ↦ ?_, fun m hm1 hm t' ht' ↦ ?_, hms⟩
  · by_cases htk' : t' ≤ T.t k
    · rw [hA₁.control t' htk', hA₂.control t' htk']
    · exact congrArg Prod.fst (hZ t' ⟨hΓ₁.tk_nonneg.trans (le_of_not_ge htk'), ht'⟩)
  · rw [htI₁ m (by omega)] at ht'
    have hF : t' ∈ Icc ((frameOf T k βnext Γ.box.Tera).tIn m) τ := by
      rw [hFtIn m (by omega)]; exact ht'
    obtain ⟨a1, a2, a3⟩ := fields₁ m hm t' ⟨ht'.1, ht'.2.trans hτ₁⟩
    obtain ⟨b1, b2, b3⟩ := fields₂ m hm t' ⟨ht'.1, ht'.2.trans hτ₂⟩
    obtain ⟨c1, c2, c3⟩ := hcg m (by change m ≤ k + 1; omega) t' hF
    exact ⟨by rw [congrFun a1 x, congrFun b1 x, congrFun c1 x],
        by rw [congrFun a2 x, congrFun b2 x, congrFun c2 x],
      by rw [congrFun a3 x, congrFun b3 x, congrFun c3 x]⟩
  · obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
    have hn' : n' < k + 1 := by omega
    rw [htI₁ (n' + 1) hm] at ht'
    obtain ⟨R₁, hK₁, -⟩ := hlay₁ (n' + 1) hm1 hm
    obtain ⟨R₂, hK₂, -⟩ := hlay₂ (n' + 1) hm1 hm
    obtain ⟨-, -, hcyc₁⟩ := hkin₁ (n' + 1) hm1 hm
    obtain ⟨-, -, hcyc₂⟩ := hkin₂ (n' + 1) hm1 hm
    have hM₁ := run_solvesStage_aux_M T T₁ k βnext hA₁ hβ₁ (n' + 1) hm
    have hM₂ := run_solvesStage_aux_M T T₂ k βnext hA₂ hβ₂ (n' + 1) hm
    have hcomp : ∀ u ∈ Icc (T.tIn (n' + 1)) τ,
        Analysis.jet (Pnorm T k βnext (n' + 1)).M (T₁.X (n' + 1) u) =
          Analysis.jet (Pnorm T k βnext (n' + 1)).M (T₂.X (n' + 1) u) ∧
        T₁.Phi (n' + 1) u (T.tIn (n' + 1)) = T₂.Phi (n' + 1) u (T.tIn (n' + 1)) ∧
        T₁.Rhat (n' + 1) u (T.tIn (n' + 1)) = T₂.Rhat (n' + 1) u (T.tIn (n' + 1)) := by
      intro u hu
      have e := congrArg (fun z : E (frameOf T k βnext Γ.box.Tera) ↦ z.2.2 ⟨n', hn'⟩)
          (hZ u ⟨(htIn0 _ hm).trans hu.1, hu.2⟩)
      have e' : (Analysis.jet (Pnorm T k βnext (n' + 1)).M (T₁.X (n' + 1) (max u (T.tIn (n' + 1)))),
          T₁.Phi (n' + 1) (max u (T.tIn (n' + 1))) (T.tIn (n' + 1)),
          T₁.Rhat (n' + 1) (max u (T.tIn (n' + 1))) (T.tIn (n' + 1))) =
        (Analysis.jet (Pnorm T k βnext (n' + 1)).M (T₂.X (n' + 1) (max u (T.tIn (n' + 1)))),
          T₂.Phi (n' + 1) (max u (T.tIn (n' + 1))) (T.tIn (n' + 1)),
          T₂.Rhat (n' + 1) (max u (T.tIn (n' + 1))) (T.tIn (n' + 1))) := e
      rw [max_eq_left hu.1] at e'
      exact ⟨congrArg Prod.fst e', congrArg Prod.fst (congrArg Prod.snd e'),
          congrArg Prod.snd (congrArg Prod.snd e')⟩
    have hX : ∀ x, T₁.X (n' + 1) t' x = T₂.X (n' + 1) t' x := by
      have hpoly :
          ∀ (T' : Tower.TowerData κ Pr) (tt : ℝ) (R : RecipeKin κ
            (T'.P (n' + 1)).M (T'.bg (n' + 1) tt))
          (hK : T'.IsKinOn (n' + 1) tt R) (hM : (T'.P (n' + 1)).M = (Pnorm T k βnext (n' + 1)).M),
          t' ∈ Icc (T'.tIn (n' + 1)) tt →
          T'.X (n' + 1) t' = Analysis.Poly.eval
            (Analysis.jet (Pnorm T k βnext (n' + 1)).M (T'.X (n' + 1) t')) := by
        intro T' tt R hK hM hmem
        have hXe : T'.X (n' + 1) t' = Analysis.Poly.eval (R.Xt t') :=
          funext fun x ↦ (hK.X_eq t' hmem x).symm
        rw [hXe, members_agree_aux_jetEval hM, (run_solvesStage_aux_castLinVec hM (R.Xt t')).2]
      intro x
      rw [hpoly T₁ t₁ R₁ hK₁ hM₁ ⟨by rw [htI₁ _ hm]; exact ht'.1, ht'.2.trans hτ₁⟩,
        hpoly T₂ t₂ R₂ hK₂ hM₂ ⟨by rw [htI₂ _ hm]; exact ht'.1, ht'.2.trans hτ₂⟩, (hcomp t' ht').1]
    refine ⟨hX, fun s hs ↦ ?_⟩
    rw [htI₁ (n' + 1) hm] at hs
    have hs₁ : s ∈ Icc (T₁.tIn (n' + 1)) t₁ := ⟨by rw [htI₁ _ hm]; exact hs.1, hs.2.trans hτ₁⟩
    have hs₂ : s ∈ Icc (T₂.tIn (n' + 1)) t₂ := ⟨by rw [htI₂ _ hm]; exact hs.1, hs.2.trans hτ₂⟩
    have ht₁' : t' ∈ Icc (T₁.tIn (n' + 1)) t₁ := ⟨by rw [htI₁ _ hm]; exact ht'.1, ht'.2.trans hτ₁⟩
    have ht₂' : t' ∈ Icc (T₂.tIn (n' + 1)) t₂ := ⟨by rw [htI₂ _ hm]; exact ht'.1, ht'.2.trans hτ₂⟩
    obtain ⟨-, hP₁, -, hR₁⟩ := hcyc₁ s hs₁ t' ht₁'
    obtain ⟨-, hP₂, -, hR₂⟩ := hcyc₂ s hs₂ t' ht₂'
    rw [htI₁ _ hm] at hP₁ hR₁
    rw [htI₂ _ hm] at hP₂ hR₂
    refine ⟨?_, ?_⟩
    · rw [hP₁, hP₂, (hcomp t' ht').2.1, (hcomp s hs).2.1]
    · rw [hR₁, hR₂, (hcomp t' ht').2.2, (hcomp s hs).2.2]

/-- Before `T.t k` any two partial runs of stage `k` agree. -/
private theorem members_agree_aux_early {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (βnext t₁ t₂ : ℝ)
    (h₁ : Tower.IsPartialRun T T₁ k c₁ βnext t₁)
    (h₂ : Tower.IsPartialRun T T₂ k c₂ βnext t₂) (τ : ℝ)
    (hτ : τ < T.t k) :
    Tower.RunsAgreeUpTo T₁ T₂ k τ := by
  obtain ⟨hA₁, -, -, -, htm₁, -⟩ := h₁
  obtain ⟨hA₂, -, -, -, htm₂, -⟩ := h₂
  have htI₁ : ∀ m, m ≤ k + 1 → T₁.tIn m = T.tIn m := fun m hm ↦ by
    change T₁.t (m - 1) = T.t (m - 1); exact (hA₁.times (m - 1) (by omega)).1
  refine ⟨fun t' ht' ↦ ?_, fun m hm t' ht' x ↦ ?_, fun m _ hm t' ht' ↦ ?_, fun hms ↦ ?_⟩
  · rw [hA₁.control t' (ht'.trans hτ.le), hA₂.control t' (ht'.trans hτ.le)]
  · obtain ⟨a1, a2, a3, -⟩ := hA₁.fields m hm t' (ht'.2.trans hτ.le)
    obtain ⟨b1, b2, b3, -⟩ := hA₂.fields m hm t' (ht'.2.trans hτ.le)
    rw [a1, a2, a3, b1, b2, b3]; exact ⟨rfl, rfl, rfl⟩
  · by_cases hmk : m ≤ k
    · refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
      · rw [(hA₁.fields m hmk t' (ht'.2.trans hτ.le)).2.2.2,
            (hA₂.fields m hmk t' (ht'.2.trans hτ.le)).2.2.2]
      · obtain ⟨p1, r1⟩ := hA₁.kin m hmk s (hs.2.trans hτ.le) t' (ht'.2.trans hτ.le)
        obtain ⟨p2, r2⟩ := hA₂.kin m hmk s (hs.2.trans hτ.le) t' (ht'.2.trans hτ.le)
        rw [p1, p2, r1, r2]; exact ⟨rfl, rfl⟩
    · exfalso
      have hm' : m = k + 1 := by omega
      rw [hm', htI₁ (k + 1) le_rfl] at ht'
      have : T.tIn (k + 1) = T.t k := by change T.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]
      rw [this] at ht'
      exact absurd (ht'.1.trans ht'.2) (not_le.2 hτ)
  · exfalso
    rcases hms with h | h
    · exact absurd (htm₁.trans_le h) (not_lt.2 hτ.le)
    · exact absurd (htm₂.trans_le h) (not_lt.2 hτ.le)

/-- If two histories agree on `[0, a]` and both solve the tower equation with the same law `φ` on
`(a, b)`, then they agree on `[0, b]`. This is one phase of the induction in
`members_agree_preCrossing`, using `volterra_unique_of_Ioo`. -/
theorem members_agree_aux_phase {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ) (Γ : StepConsts k)
    (hΓ₁ : StepFactsCore T T₁ k βnext c₁ t₁ Γ) (hΓ₂ : StepFactsCore T T₂ k βnext c₂ t₂ Γ)
    (φ : SteeringLaw (frameOf T k βnext Γ.box.Tera)) {L M : ℝ}
    (hVF : ∀ (t₀ T' : ℝ) (h : ℝ → E (frameOf T k βnext Γ.box.Tera)), 0 ≤ t₀ → t₀ ≤ T' →
      T' ≤ Γ.box.Tera →
      ContinuousOn h (Icc 0 t₀) →
      (∀ s ∈ Icc 0 t₀, h s ∈ Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) →
      HistOK (frameOf T k βnext Γ.box.Tera) κ Pr h t₀ Γ.R →
      Kit.IsVolterraField (G (frameOf T k βnext Γ.box.Tera) κ Pr φ) 0 t₀ T' h
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) L M)
    (a b : ℝ) (hka : T.t k ≤ a) (hab : a ≤ b) (hb₁ : b ≤ t₁) (hb₂ : b ≤ t₂)
    (hZa : ∀ s ∈ Icc 0 a, (historyOf T T₁ k βnext Γ.box.Tera) s =
      (historyOf T T₂ k βnext Γ.box.Tera) s)
    (hd₁ : ∀ t ∈ Ioo a b, HasDerivAt (historyOf T T₁ k βnext Γ.box.Tera)
      (G (frameOf T k βnext Γ.box.Tera) κ Pr φ t (historyOf T T₁ k βnext Γ.box.Tera)) t)
    (hd₂ : ∀ t ∈ Ioo a b, HasDerivAt (historyOf T T₂ k βnext Γ.box.Tera)
      (G (frameOf T k βnext Γ.box.Tera) κ Pr φ t (historyOf T T₂ k βnext Γ.box.Tera)) t) :
    ∀ s ∈ Icc 0 b, (historyOf T T₁ k βnext Γ.box.Tera) s =
      (historyOf T T₂ k βnext Γ.box.Tera) s := by
  have hmem₁ : ∀ s ∈ Icc 0 t₁, (historyOf T T₁ k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ₁.mem s hs (mem_closedBall_self hΓ₁.r_pos.le)
  have hmem₂ : ∀ s ∈ Icc 0 t₂, (historyOf T T₂ k βnext Γ.box.Tera) s ∈
      Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := fun s hs ↦
    hΓ₂.mem s hs (mem_closedBall_self hΓ₂.r_pos.le)
  have hT₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have h0a : 0 ≤ a := hΓ₁.tk_nonneg.trans hka
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have hH : HistOK (frameOf T k βnext Γ.box.Tera) κ Pr
      (historyOf T T₁ k βnext Γ.box.Tera) a Γ.R := by
    refine ⟨fun n hn ↦ ?_, hΓ₁.histOK.Aflat⟩
    have := hΓ₁.frameOK.tIn_mono n (k + 1) hn
    rw [hFtIn (k + 1) le_rfl, show T.tIn (k + 1) = T.t k from by rfl] at this
    exact this.trans hka
  have hV := hVF a b (historyOf T T₁ k βnext Γ.box.Tera) h0a hab (hb₁.trans hT₁)
      (hΓ₁.cont.mono (Icc_subset_Icc_right (hab.trans hb₁)))
    (fun s hs ↦ hmem₁ s ⟨hs.1, hs.2.trans (hab.trans hb₁)⟩) hH
  have hf : Kit.VolterraAdm 0 a b (historyOf T T₁ k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
      (historyOf T T₁ k βnext Γ.box.Tera) :=
    ⟨fun _ _ ↦ rfl, hΓ₁.cont.mono (Icc_subset_Icc_right hb₁), fun s hs ↦
      hmem₁ s ⟨h0a.trans hs.1, hs.2.trans hb₁⟩⟩
  have hg : Kit.VolterraAdm 0 a b (historyOf T T₁ k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
      (historyOf T T₂ k βnext Γ.box.Tera) :=
    ⟨fun s hs ↦ (hZa s hs).symm, hΓ₂.cont.mono (Icc_subset_Icc_right hb₂),
      fun s hs ↦ hmem₂ s ⟨h0a.trans hs.1, hs.2.trans hb₂⟩⟩
  exact volterra_unique_of_Ioo h0a hV.lipschitz hf hg hd₁ hd₂

/-- The open loop law is as regular as the window law, with the bound `Mw` raised by
`|ϖ| |ψ₀| e^{-4} / flatZ`. -/
private theorem members_agree_aux_lawO (F : Frame) (pd : PhaseData) (Tera R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) {RJ Lw Mw : ℝ}
    (hW : LawReg F (lawW F) Tera R γ c r₀ RJ Lw Mw) :
    LawReg F (lawO F pd) Tera R γ c r₀ RJ Lw
      (Mw + |pd.varpi| * |pd.psi0| * |Real.exp (-4) / flatZ|) := by
  have hH : ∀ x, |deriv flatStep x| ≤ |Real.exp (-4) / flatZ| := fun x ↦ by
    rw [abs_of_nonneg (ReducedSystem.flatStep_monotone.2 x)]
    exact (ReducedSystem.flatStep_deriv_le x).trans (le_abs_self _)
  have hHc : Continuous (deriv flatStep) :=
    ReducedSystem.flatStep_contDiff.continuous_deriv (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have h2 : Continuous (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (w.1 - pd.manStart))) :=
      continuous_const.mul (hHc.comp (continuous_const.mul (continuous_fst.sub continuous_const)))
    exact hW.cont.add h2.continuousOn
  · intro t ht z hz J hJ
    have h1 := hW.bound t ht z hz J hJ
    have h2 : |pd.varpi * pd.psi0 * deriv flatStep (pd.varpi * (t - pd.manStart))| ≤
        |pd.varpi| * |pd.psi0| * |Real.exp (-4) / flatZ| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hH _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro t ht z hz z' hz' J hJ J' hJ'
    have h := hW.lip t ht z hz z' hz' J hJ J' hJ'
    have heq : lawO F pd t z J - lawO F pd t z' J' = lawW F t z J - lawW F t z' J' := by
      unfold lawO; ring
    rw [heq]; exact h

/-- Two members of the family are the same tower until the crossing. For any `τ` up to `min t₁ t₂`
and not past the first member's crossing, the runs agree up to `τ`. If the first member crosses at
`sv` with slope `σv` within both runs, so does the second, with the same crossing time, slow clock
rate, `psi0 (k + 1)` and manoeuvre start. -/
theorem members_agree_preCrossing {κ : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ) (Γ : StepConsts k)
    (h₁ : Tower.IsPartialRun T T₁ k c₁ βnext t₁) (hB₁ : T₁.BaseOK)
    (hΓ₁ : StepFactsCore T T₁ k βnext c₁ t₁ Γ)
    (h₂ : Tower.IsPartialRun T T₂ k c₂ βnext t₂) (hB₂ : T₂.BaseOK)
    (hΓ₂ : StepFactsCore T T₂ k βnext c₂ t₂ Γ) :
    (∀ τ : ℝ, τ ≤ min t₁ t₂ → (∀ sv : ℝ, Crossed T₁ k sv → τ ≤ T₁.ofSlow k sv) →
      Tower.RunsAgreeUpTo T₁ T₂ k τ) ∧
    (∀ sv σv : ℝ, T₁.manStart (k + 1) ≤ min t₁ t₂ → Crossed T₁ k sv → CrossSlope T₁ k sv σv →
      T₁.ofSlow k sv ≤ min t₁ t₂ →
      Crossed T₂ k sv ∧ CrossSlope T₂ k sv σv ∧ T₂.ofSlow k sv = T₁.ofSlow k sv ∧
      T₂.varpiS k = T₁.varpiS k ∧
        T₂.psi0 (k + 1) = T₁.psi0 (k + 1) ∧ T₂.manStart (k + 1) = T₁.manStart (k + 1)) := by
  have hFOK := hΓ₁.frameOK
  obtain ⟨RJ, hRJ0, -, hfield⟩ :=
    tower_field (frameOf T k βnext Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK
  obtain ⟨Lw, Mw, -, -, hregW⟩ :=
    lawW_reg (frameOf T k βnext Γ.box.Tera) Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg
        hFOK.c_pos hRJ0
  obtain ⟨LW, MW, -, -, hVFW⟩ := hfield Lw Mw
  obtain ⟨-, -, win₁, open₁⟩ := run_solvesStage_aux_pre T T₁ k βnext c₁ t₁ Γ h₁ hB₁ hΓ₁
  obtain ⟨-, -, win₂, open₂⟩ := run_solvesStage_aux_pre T T₂ k βnext c₂ t₂ Γ h₂ hB₂ hΓ₂
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨hA₁, -, -, htk₁, htm₁, -, hlt7₁, heq8₁, -, -, -, -, hman₁, -⟩ := h₁'
  obtain ⟨hA₂, -, -, htk₂, htm₂, -, hlt7₂, heq8₂, -, -, -, -, hman₂, -⟩ := h₂'
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T k βnext Γ.box.Tera).tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    exact this
  have hmk : T.tIn k ≤ T.t k := htInk k (by omega)
  have hpre := members_agree_aux_prefix T T₁ T₂ k βnext Γ.box.Tera c₁ c₂ t₁ t₂ h₁ h₂ htInk
  have hψ₁ : T₁.manStart (k + 1) ≤ t₁ → 0 < T₁.psi0 (k + 1) :=
    fun h ↦ hΓ₁.boxOK.psi.trans_le (hΓ₁.psi0 h).1
  have hψ₂ : T₂.manStart (k + 1) ≤ t₂ → 0 < T₂.psi0 (k + 1) :=
    fun h ↦ hΓ₂.boxOK.psi.trans_le (hΓ₂.psi0 h).1
  have hϖ₁ : T₁.manStart (k + 1) ≤ t₁ → 0 < T₁.varpiS k :=
    fun h ↦ hΓ₁.boxOK.varpi.trans_le (hΓ₁.varpi h).1
  have hϖ₂ : T₂.manStart (k + 1) ≤ t₂ → 0 < T₂.varpiS k :=
    fun h ↦ hΓ₂.boxOK.varpi.trans_le (hΓ₂.varpi h).1
  have hm₁0 : 0 ≤ T₁.manStart (k + 1) := hΓ₁.tk_nonneg.trans htm₁.le
  have hm₂0 : 0 ≤ T₂.manStart (k + 1) := hΓ₂.tk_nonneg.trans htm₂.le
  have hC₁ : ∀ t, T.t k ≤ t →
      T₁.childC k t = T₁.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1
      ((historyOf T T₁ k βnext Γ.box.Tera) t) :=
    fun t ht ↦ members_agree_aux_childC T T₁ k βnext Γ.box.Tera t ht hmk
  have hC₂ : ∀ t, T.t k ≤ t →
      T₂.childC k t = T₂.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1
      ((historyOf T T₂ k βnext Γ.box.Tera) t) :=
    fun t ht ↦ members_agree_aux_childC T T₂ k βnext Γ.box.Tera t ht hmk
  have hslow₁ : ∀ t', T₁.slow k t' = T₁.varpiS k * (t' - T₁.manStart (k + 1)) := fun _ ↦ rfl
  have hslow₂ : ∀ t', T₂.slow k t' = T₂.varpiS k * (t' - T₂.manStart (k + 1)) := fun _ ↦ rfl
  have slowfacts : ∀ (U : Tower.TowerData κ Pr), 0 < U.varpiS k →
      (∀ s, U.slow k (U.ofSlow k s) = s) ∧ StrictMono (U.ofSlow k) ∧
      (∀ s, 0 ≤ s → U.manStart (k + 1) ≤ U.ofSlow k s) := by
    intro U hϖ
    refine ⟨fun s ↦ ?_, fun a b hab ↦ ?_, fun s hs ↦ ?_⟩
    · change U.varpiS k * (U.ofSlow k s - U.manStart (k + 1)) = s
      unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
    · unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖ]
    · unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have HIT : ∀ u, u ≤ t₁ → u ≤ t₂ →
      (∀ s ∈ Icc 0 u, (historyOf T T₁ k βnext Γ.box.Tera) s =
        (historyOf T T₂ k βnext Γ.box.Tera) s) →
      (T₁.manStart (k + 1) ≤ u ∨ T₂.manStart (k + 1) ≤ u) → T₁.manStart (k + 1) =
        T₂.manStart (k + 1) := by
    intro u hu₁ hu₂ hZu hor
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [hB₁.manStart1, hB₂.manStart1, hA₁.base, hA₂.base]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm₁u : T₁.manStart (k + 1) ≤ u := hor.elim id (fun h ↦ hlt.le.trans h)
        have e1 := heq8₁ (hm₁u.trans hu₁)
        have e2 := hlt7₂ hk _ ⟨htm₁.le, hm₁u.trans hu₂⟩ hlt
        rw [hC₁ _ htm₁.le] at e1
        rw [hC₂ _ htm₁.le, ← hZu _ ⟨hm₁0, hm₁u⟩] at e2
        have hc : Cof (frameOf T k βnext Γ.box.Tera) 1
            ((historyOf T T₁ k βnext Γ.box.Tera) (T₁.manStart (k + 1))) =
            Tower.TowerData.entryXOf (k + 1) := by
          grind
        rw [hc] at e2
        linarith [mul_comm (T₂.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))]
      · have hm₂u : T₂.manStart (k + 1) ≤ u := hor.elim (fun h ↦ hgt.le.trans h) id
        have e1 := heq8₂ (hm₂u.trans hu₂)
        have e2 := hlt7₁ hk _ ⟨htm₂.le, hm₂u.trans hu₁⟩ hgt
        rw [hC₂ _ htm₂.le, ← hZu _ ⟨hm₂0, hm₂u⟩] at e1
        rw [hC₁ _ htm₂.le] at e2
        have hc : Cof (frameOf T k βnext Γ.box.Tera) 1
            ((historyOf T T₁ k βnext Γ.box.Tera) (T₂.manStart (k + 1))) =
            Tower.TowerData.entryXOf (k + 1) := by
          grind
        rw [hc] at e2
        linarith [mul_comm (T₁.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))]
  have hβ : ∀ s, 0 ≤ s → 0 < T₁.varpiS k → 0 < T₂.varpiS k → T₁.manStart (k + 1) =
      T₂.manStart (k + 1) →
      T₁.psi0 (k + 1) = T₂.psi0 (k + 1) → T₁.varpiS k = T₂.varpiS k →
      (historyOf T T₁ k βnext Γ.box.Tera) (T₁.ofSlow k s) =
      (historyOf T T₂ k βnext Γ.box.Tera) (T₁.ofSlow k s) →
      overTilt (T₁.psi0 (k + 1)) (flatControl s) (T₁.childC k (T₁.ofSlow k s)) =
        overTilt (T₂.psi0 (k + 1)) (flatControl s) (T₂.childC k (T₂.ofSlow k s)) := by
    intro s hs hϖa hϖb hms hψ0 hϖ hZs
    obtain ⟨-, -, hof0₁⟩ := slowfacts T₁ hϖa
    obtain ⟨-, -, hof0₂⟩ := slowfacts T₂ hϖb
    have hofs : T₁.ofSlow k s = T₂.ofSlow k s := by unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    rw [hC₁ _ (htm₁.le.trans (hof0₁ s hs)), hC₂ _ (htm₂.le.trans (hof0₂ s hs)), ← hofs, hZs, hψ0]
  have CORE : ∀ τ, T.t k ≤ τ → τ ≤ t₁ → τ ≤ t₂ → (∀ sv : ℝ, Crossed T₁ k sv → τ ≤ T₁.ofSlow k sv) →
      ∀ s ∈ Icc 0 τ, (historyOf T T₁ k βnext Γ.box.Tera) s =
        (historyOf T T₂ k βnext Γ.box.Tera) s := by
    intro τ _ hτ₁ hτ₂ hcr
    set w : ℝ := min τ (min (T₁.manStart (k + 1)) (T₂.manStart (k + 1)))
    have hwτ : w ≤ τ := min_le_left _ _
    have hwm₁ : w ≤ T₁.manStart (k + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hwm₂ : w ≤ T₂.manStart (k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hw : ∀ s ∈ Icc 0 w, (historyOf T T₁ k βnext Γ.box.Tera) s =
        (historyOf T T₂ k βnext Γ.box.Tera) s := by
      rcases le_or_gt w (T.t k) with hwk | hwk
      · exact fun s hs ↦ hpre s ⟨hs.1, hs.2.trans hwk⟩
      · exact members_agree_aux_phase T T₁ T₂ k βnext c₁ c₂ t₁ t₂ Γ hΓ₁ hΓ₂
            (lawW (frameOf T k βnext Γ.box.Tera)) (hVFW _ hregW) (T.t k) w
          le_rfl hwk.le (hwτ.trans hτ₁) (hwτ.trans hτ₂) hpre
          (fun t ht ↦ win₁ t ⟨ht.1, lt_min (ht.2.trans_le (hwτ.trans hτ₁)) (ht.2.trans_le hwm₁)⟩)
          (fun t ht ↦ win₂ t ⟨ht.1, lt_min (ht.2.trans_le (hwτ.trans hτ₂)) (ht.2.trans_le hwm₂)⟩)
    by_cases hτm : τ ≤ min (T₁.manStart (k + 1)) (T₂.manStart (k + 1))
    · rw [show w = τ from min_eq_left hτm] at hw; exact hw
    have hτm' : min (T₁.manStart (k + 1)) (T₂.manStart (k + 1)) < τ := lt_of_not_ge hτm
    have hwm : w = min (T₁.manStart (k + 1)) (T₂.manStart (k + 1)) := min_eq_right hτm'.le
    have hms : T₁.manStart (k + 1) = T₂.manStart (k + 1) := by
      refine HIT w (hwτ.trans hτ₁) (hwτ.trans hτ₂) hw ?_
      rcases le_total (T₁.manStart (k + 1)) (T₂.manStart (k + 1)) with h | h
      · left; rw [hwm, min_eq_left h]
      · right; rw [hwm, min_eq_right h]
    have hw₁ : w = T₁.manStart (k + 1) := by rw [hwm, ← hms, min_self]
    have hm₁τ : T₁.manStart (k + 1) ≤ τ := hw₁ ▸ hwτ
    have hm₂τ : T₂.manStart (k + 1) ≤ τ := hms ▸ hm₁τ
    have hϖ₁' := hϖ₁ (hm₁τ.trans hτ₁)
    have hϖ₂' := hϖ₂ (hm₂τ.trans hτ₂)
    obtain ⟨hofs₁, hofmono₁, hof0₁⟩ := slowfacts T₁ hϖ₁'
    obtain ⟨hofs₂, hofmono₂, hof0₂⟩ := slowfacts T₂ hϖ₂'
    obtain ⟨-, ψr₁, pe₁, C₁, SD₁, -, -, hexc₁, hCψ₁⟩ := hman₁ (hm₁τ.trans hτ₁)
    obtain ⟨-, ψr₂, pe₂, C₂, SD₂, -, -, hexc₂, hCψ₂⟩ := hman₂ (hm₂τ.trans hτ₂)
    obtain ⟨sv₁, σ₁, hpos₁, hlt₁, heq₁, -, -, -⟩ := hexc₁
    obtain ⟨sv₂, σ₂, hpos₂, hlt₂, heq₂, -, -, -⟩ := hexc₂
    obtain ⟨hψ0, hϖ⟩ := members_agree_aux_psi0 T T₁ T₂ k βnext Γ.box.Tera c₁ c₂ t₁ t₂ h₁ h₂ hmk hms
      (hm₁τ.trans hτ₁) (hm₂τ.trans hτ₂) (hw _ ⟨hm₁0, hw₁ ▸ le_rfl⟩)
    have hofs : ∀ s, T₁.ofSlow k s = T₂.ofSlow k s := fun s ↦ by
      unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    have hCC₁ : ∀ s, 0 ≤ s → T₁.ofSlow k s ≤ t₁ → C₁ s = T₁.childC k (T₁.ofSlow k s) :=
      fun s hs hst ↦ by
      have := (hCψ₁ _ ⟨hof0₁ s hs, hst⟩).1; rwa [hofs₁] at this
    have hCC₂ : ∀ s, 0 ≤ s → T₂.ofSlow k s ≤ t₂ → C₂ s = T₂.childC k (T₂.ofSlow k s) :=
      fun s hs hst ↦ by
      have := (hCψ₂ _ ⟨hof0₂ s hs, hst⟩).1; rwa [hofs₂] at this
    have hsv₁ : T₁.slow k τ ≤ sv₁ := by
      by_contra hcon
      have hcon' : sv₁ < T₁.slow k τ := lt_of_not_ge hcon
      have hofτ : T₁.ofSlow k sv₁ < τ := by
        have := hofmono₁ hcon'
        rwa [show T₁.ofSlow k (T₁.slow k τ) = τ from by
          rw [hslow₁]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₁'.ne']; ring] at this
      have hX : Crossed T₁ k sv₁ := by
        refine ⟨hpos₁, fun s hs ↦ ?_, ?_⟩
        · rw [← hCC₁ s hs.1 (((hofmono₁ hs.2).trans hofτ).le.trans hτ₁)]; exact hlt₁ s hs
        · rw [← hCC₁ sv₁ hpos₁.le (hofτ.le.trans hτ₁)]; exact heq₁
      exact absurd (hcr sv₁ hX) (not_le.2 hofτ)
    set e : ℝ := min τ (T₂.ofSlow k sv₂)
    have heτ : e ≤ τ := min_le_left _ _
    have hm₁e : T₁.manStart (k + 1) ≤ e := le_min hm₁τ (by rw [hms]; exact hof0₂ _ hpos₂.le)
    have hm₂e : T₂.manStart (k + 1) ≤ e := hms ▸ hm₁e
    have hnc₁ : ∀ s ∈ Ico 0 (T₁.slow k e),
        overTilt (T₁.psi0 (k + 1)) (flatControl s) (T₁.childC k (T₁.ofSlow k s)) < 1 := by
      intro s hs
      have hse : s < T₁.slow k τ := hs.2.trans_le (by cas)
      have hs1 : s < sv₁ := hse.trans_le hsv₁
      have hofst : T₁.ofSlow k s ≤ t₁ := by
        have := hofmono₁ hse
        rw [show T₁.ofSlow k (T₁.slow k τ) = τ from by
          rw [hslow₁]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₁'.ne']; ring] at this
        exact this.le.trans hτ₁
      rw [← hCC₁ s hs.1 hofst]; exact hlt₁ s ⟨hs.1, hs1⟩
    have hnc₂ : ∀ s ∈ Ico 0 (T₂.slow k e),
        overTilt (T₂.psi0 (k + 1)) (flatControl s) (T₂.childC k (T₂.ofSlow k s)) < 1 := by
      intro s hs
      have hse : s < sv₂ := hs.2.trans_le (by
        rw [← hofs₂ sv₂, hslow₂, hslow₂]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) _) hϖ₂'.le)
      have hoe : T₂.ofSlow k (T₂.slow k e) = e := by
        rw [hslow₂]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₂'.ne']; ring
      have hofst : T₂.ofSlow k s ≤ t₂ := by
        have h1 := hofmono₂ hs.2
        rw [hoe] at h1
        exact h1.le.trans (heτ.trans hτ₂)
      rw [← hCC₂ s hs.1 hofst]; exact hlt₂ s ⟨hs.1, hse⟩
    set pd₁ : PhaseData := phaseDataOf T₁ k 0 Γ.box.sigLo c₁.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
    have hlaw : lawO (frameOf T k βnext Γ.box.Tera)
        (phaseDataOf T₂ k 0 Γ.box.sigLo c₂.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) =
        lawO (frameOf T k βnext Γ.box.Tera) pd₁ := by
      funext t z J
      change lawW (frameOf T k βnext Γ.box.Tera) t z J + T₂.varpiS k * T₂.psi0 (k + 1) *
          deriv flatStep (T₂.varpiS k * (t - T₂.manStart (k + 1))) =
        lawW (frameOf T k βnext Γ.box.Tera) t z J + T₁.varpiS k * T₁.psi0 (k + 1) *
          deriv flatStep (T₁.varpiS k * (t - T₁.manStart (k + 1)))
      rw [hψ0, hϖ, hms]
    have hregO := members_agree_aux_lawO (frameOf T k βnext Γ.box.Tera) pd₁ Γ.box.Tera Γ.R
        Γ.γ Γ.c Γ.r₀ hregW
    obtain ⟨LO, MO, -, -, hVFO⟩ :=
      hfield Lw (Mw + |pd₁.varpi| * |pd₁.psi0| * |Real.exp (-4) / flatZ|)
    have he : ∀ s ∈ Icc 0 e, (historyOf T T₁ k βnext Γ.box.Tera) s =
        (historyOf T T₂ k βnext Γ.box.Tera) s :=
      members_agree_aux_phase T T₁ T₂ k βnext c₁ c₂ t₁ t₂ Γ hΓ₁ hΓ₂
        (lawO (frameOf T k βnext Γ.box.Tera) pd₁) (hVFO _ hregO)
        (T₁.manStart (k + 1)) e htm₁.le hm₁e (heτ.trans hτ₁) (heτ.trans hτ₂)
          (fun s hs ↦ hw s (hw₁ ▸ hs))
        (fun t ht ↦ open₁ 0 Γ.box.sigLo e hm₁e (heτ.trans hτ₁) hnc₁ t ht)
        (fun t ht ↦ by
          have := open₂ 0 Γ.box.sigLo e hm₂e (heτ.trans hτ₂) hnc₂ t ⟨hms ▸ ht.1, ht.2⟩
          rwa [hlaw] at this)
    rcases lt_or_ge (T₂.ofSlow k sv₂) τ with hbad | hgood
    · exfalso
      have heq : e = T₂.ofSlow k sv₂ := min_eq_right hbad.le
      have hX : Crossed T₁ k sv₂ := by
        have hagree : ∀ s ∈ Icc 0 sv₂,
            overTilt (T₁.psi0 (k + 1)) (flatControl s) (T₁.childC k (T₁.ofSlow k s)) =
            overTilt (T₂.psi0 (k + 1)) (flatControl s) (T₂.childC k (T₂.ofSlow k s)) := fun s hs ↦
          hβ s hs.1 hϖ₁' hϖ₂' hms hψ0 hϖ (he _ ⟨hm₁0.trans (hof0₁ s hs.1), by
            rw [heq, hofs]; exact (hofmono₂.monotone hs.2)⟩)
        refine ⟨hpos₂, fun s hs ↦ ?_, ?_⟩
        · rw [hagree s ⟨hs.1, hs.2.le⟩, ← hCC₂ s hs.1 (((hofmono₂ hs.2).trans hbad).le.trans hτ₂)]
          exact hlt₂ s hs
        · rw [hagree sv₂ ⟨hpos₂.le, le_rfl⟩, ← hCC₂ sv₂ hpos₂.le (hbad.le.trans hτ₂)]; exact heq₂
      have := hcr sv₂ hX
      rw [hofs] at this
      exact absurd this (not_le.2 hbad)
    · rw [show e = τ from min_eq_left hgood] at he; exact he
  refine ⟨fun τ hτ hcr ↦ ?_, fun sv σv hmst hX hS hle ↦ ?_⟩
  · rcases lt_or_ge τ (T.t k) with hlt | hge
    · exact members_agree_aux_early T T₁ T₂ k c₁ c₂ βnext t₁ t₂ h₁ h₂ τ hlt
    · have hZ := CORE τ hge (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hcr
      exact members_agree_aux_agree T T₁ T₂ k βnext c₁ c₂ t₁ t₂ Γ h₁ hB₁ hΓ₁ h₂ hB₂ hΓ₂ τ
        (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hge hZ
        (fun hor ↦ HIT τ (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hZ hor)
  · set τ : ℝ := T₁.ofSlow k sv with hτdef
    have hcr : ∀ sv' : ℝ, Crossed T₁ k sv' → τ ≤ T₁.ofSlow k sv' := fun sv' h' ↦ by
      rw [hτdef, crossed_unique T₁ k hX h']
    have hτ₁ : τ ≤ t₁ := hle.trans (min_le_left _ _)
    have hτ₂ : τ ≤ t₂ := hle.trans (min_le_right _ _)
    have hϖ₁' := hϖ₁ (hmst.trans (min_le_left _ _))
    obtain ⟨_, hofmono₁, hof0₁⟩ := slowfacts T₁ hϖ₁'
    have hm₁τ : T₁.manStart (k + 1) ≤ τ := hof0₁ sv hX.1.le
    have hkτ : T.t k ≤ τ := htm₁.le.trans hm₁τ
    have hZ := CORE τ hkτ hτ₁ hτ₂ hcr
    have hms := HIT τ hτ₁ hτ₂ hZ (Or.inl hm₁τ)
    have hϖ₂' := hϖ₂ ((hms ▸ hm₁τ).trans hτ₂)
    obtain ⟨hψ0, hϖ⟩ := members_agree_aux_psi0 T T₁ T₂ k βnext Γ.box.Tera c₁ c₂ t₁ t₂ h₁ h₂ hmk hms
      (hm₁τ.trans hτ₁) (hms ▸ hm₁τ.trans hτ₂) (hZ _ ⟨hm₁0, hm₁τ⟩)
    have hofs : ∀ s, T₁.ofSlow k s = T₂.ofSlow k s := fun s ↦ by
      unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    have hβ' : ∀ s, s ≤ sv → overTilt (T₂.psi0 (k + 1)) (flatControl s)
        (T₂.childC k (T₂.ofSlow k s)) =
        overTilt (T₁.psi0 (k + 1)) (flatControl s) (T₁.childC k (T₁.ofSlow k s)) := by
      intro s hs
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [run_solvesStagePost_aux_beta_nonpos _ _ s hs0,
            run_solvesStagePost_aux_beta_nonpos _ _ s hs0]
      · exact (hβ s hs0.le hϖ₁' hϖ₂' hms hψ0 hϖ
            (hZ _ ⟨hm₁0.trans (hof0₁ s hs0.le), hofmono₁.monotone hs⟩)).symm
    refine ⟨⟨hX.1, fun s hs ↦ by
      rw [hβ' s hs.2.le]; exact hX.2.1 s hs, by rw [hβ' sv le_rfl]; exact hX.2.2⟩,
      ?_, (hofs sv).symm, hϖ.symm, hψ0.symm, hms.symm⟩
    change HasDerivWithinAt (fun s ↦
        overTilt (T₂.psi0 (k + 1)) (flatControl s) (T₂.childC k (T₂.ofSlow k s))) σv
      (Iic sv) sv
    exact (show HasDerivWithinAt (fun s ↦
        overTilt (T₁.psi0 (k + 1)) (flatControl s) (T₁.childC k (T₁.ofSlow k s)))
      σv (Iic sv) sv from hS).congr (fun s hs ↦ hβ' s hs) (hβ' sv le_rfl)

/-- Two runs that agree up to `τ`, have the same base and start their layers by `τ` give the same
history on `[0, τ]`. -/
theorem historyOf_congr_of_agree {κ : ℝ} {Pr : Profiles} (T T₁ T₂ : Tower.TowerData κ Pr) (k : ℕ)
    (βnext horizon τ : ℝ)
    (h : Tower.RunsAgreeUpTo T₁ T₂ k τ) (hbase : T₁.base = T₂.base)
    (htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.tIn m = T.tIn m ∧ T.tIn m ≤ τ) :
    ∀ s ∈ Icc 0 τ, historyOf T T₁ k βnext horizon s = historyOf T T₂ k βnext horizon s := by
  intro s hs
  obtain ⟨hψ, -, hkin, -⟩ := h
  have hOm : T₁.Om0 s = T₂.Om0 s := by
    unfold Tower.TowerData.Om0
    rw [hbase]
    congr 1
    refine intervalIntegral.integral_congr fun τ' hτ' ↦ ?_
    rw [uIcc_of_le hs.1] at hτ'
    show Real.sin (T₁.ψ τ') = Real.sin (T₂.ψ τ')
    rw [hψ τ' (hτ'.2.trans hs.2)]
  unfold historyOf
  refine Prod.ext (hψ s hs.2) (Prod.ext hOm ?_)
  funext i
  have hi : i.val < k + 1 := i.isLt
  have hi1 : 1 ≤ i.val + 1 := by omega
  have hi2 : i.val + 1 ≤ k + 1 := by omega
  obtain ⟨ht₁, hτ⟩ := htin (i.val + 1) hi1 hi2
  have hmem : max s (T.tIn (i.val + 1)) ∈ Icc (T₁.tIn (i.val + 1)) τ :=
    ⟨ht₁ ▸ le_max_right _ _, max_le hs.2 hτ⟩
  have hmem0 : T.tIn (i.val + 1) ∈ Icc (T₁.tIn (i.val + 1)) τ := ⟨ht₁ ▸ le_rfl, hτ⟩
  obtain ⟨hX, hPR⟩ := hkin (i.val + 1) hi1 hi2 _ hmem
  obtain ⟨hPhi, hRhat⟩ := hPR _ hmem0
  have hXf : T₁.X (i.val + 1) (max s (T.tIn (i.val + 1))) =
      T₂.X (i.val + 1) (max s (T.tIn (i.val + 1))) := funext hX
  dsimp only
  rw [hXf, hPhi, hRhat]

/-- On a compact box of parameters, both partial derivatives of the flat over-tilt control are
Lipschitz in the hump length `D` with one constant `KP`. -/
theorem members_close_overTilt_aux_lipD (ψlo ψhi σlo σhi Dlo Dhi ulo uhi Clo Chi : ℝ)
    (hψlo : 0 < ψlo) (hψhi : ψhi ≤ 1)
    (hDlo : 0 < Dlo) (hClo : 0 < Clo) :
    ∃ KP : ℝ, 0 ≤ KP ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ σv ∈ Icc σlo σhi, ∀ D ∈ Icc Dlo Dhi,
      ∀ D' ∈ Icc Dlo Dhi,
      ∀ u ∈ Icc ulo uhi, ∀ C ∈ Icc Clo Chi,
      |deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D x C) u -
          deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D' x C) u| ≤
        KP * |D - D'| ∧
      |deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u x) C -
          deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D' u x) C| ≤
        KP * |D - D'| := by
  have hΩ := flatOverTiltControl_box_bounds_aux_open
  have hG := flatOverTiltControl_contDiffOn5
  have hK :
      IsCompact (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKc :
      Convex ℝ (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))
  have hcos : ∀ x ∈ Icc ψlo ψhi, Real.cos x ≠ 0 := fun x hx ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hx.1],
      by linarith [Real.pi_gt_three, hx.2]⟩).ne'
  have hKΩ : Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) ⊆
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', hcos w.1 hw.1, (hDlo.trans_le hw.2.2.1.1).ne',
      (hClo.trans_le hw.2.2.2.2.1).ne'⟩
  have hGu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 1, 0) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hGC : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 0, 1) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B₁, L₁, _, hL₁0, -, hL₁⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGu.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₂, L₂, _, hL₂0, -, hL₂⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨max L₁ L₂, by positivity, ?_⟩
  intro ψ₀ hψ σv hσ D hD D' hD' u hu C hC
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu, hC⟩
  have hw' : ((ψ₀, σv, D', u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD', hu, hC⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  obtain ⟨su, sC⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) (hDlo.trans_le hD.1).ne' hCne
  obtain ⟨su', sC'⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) (hDlo.trans_le hD'.1).ne' hCne
  have hn : ‖((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) - (ψ₀, σv, D', u, C)‖ ≤ |D - D'| := by norm_num
  have h0 : 0 ≤ |D - D'| := abs_nonneg _
  constructor
  · rw [su, su']
    exact (hL₁ _ hw _ hw').trans
        ((mul_le_mul_of_nonneg_left hn hL₁0).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
  · rw [sC, sC']
    exact (hL₂ _ hw _ hw').trans
        ((mul_le_mul_of_nonneg_left hn hL₂0).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))

/-- A function on `[a, b]` whose derivative on `(a, b)` is bounded by `C` is `C`-Lipschitz on
`[a, b]`. -/
theorem members_close_overTilt_aux_lipT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : ℝ → E}
    {a b C : ℝ} (hcont : ContinuousOn f (Icc a b)) (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ C) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤
      C * |x - y| := by
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖f x - f y‖ ≤ C * |x - y| := by
    intro x hx y hy
    have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hder z hz).hasDerivWithinAt) hbd hy hx
    rwa [Real.norm_eq_abs] at h
  rcases lt_or_ge a b with hab | hab
  swap
  · intro x hx y hy
    have hxy : x = y := le_antisymm (hx.2.trans (hab.trans hy.1)) (hy.2.trans (hab.trans hx.1))
    rw [hxy, sub_self, norm_zero, sub_self, abs_zero, mul_zero]
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have step : ∀ y ∈ Ioo a b, ∀ x ∈ Icc a b, ‖f x - f y‖ ≤ C * |x - y| := by
    intro y hy x hx
    have hxc : x ∈ closure (Ioo a b) := by rw [hcl]; exact hx
    refine ContinuousWithinAt.closure_le hxc ?_ ?_ (fun x' hx' ↦ key x' hx' y hy)
    · exact (((hcont x hx).mono Ioo_subset_Icc_self).sub continuousWithinAt_const).norm
    · exact (continuous_const.mul
          (continuous_abs.comp (continuous_id.sub continuous_const))).continuousWithinAt
  intro x hx y hy
  have hyc : y ∈ closure (Ioo a b) := by rw [hcl]; exact hy
  refine ContinuousWithinAt.closure_le hyc ?_ ?_ (fun y' hy' ↦ step y' hy' x hx)
  · exact (continuousWithinAt_const.sub ((hcont y hy).mono Ioo_subset_Icc_self)).norm
  · exact (continuous_const.mul
        (continuous_abs.comp (continuous_const.sub continuous_id))).continuousWithinAt

/-- `HistOK` survives moving the cut time `t₀` to any `t₀'` that is still past all layer start
times. -/
theorem members_close_overTilt_aux_histOK {κ : ℝ} {Pr : Profiles} (F : Frame)
    {h : ℝ → E F} {t₀ t₀' R : ℝ}
    (hH : HistOK F κ Pr h t₀ R) (ht : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀') : HistOK F κ Pr h t₀' R :=
  ⟨ht, hH.Aflat⟩

/-- The difference of two over-tilt laws that differ only in the hump length, written through the
differences of the partial derivatives `dPu` and `dPC` of the control. -/
theorem members_close_overTilt_aux_lawV_sub (F : Frame) (pd : PhaseData) (hϖ : pd.varpi ≠ 0)
    (D' : ℝ) (t : ℝ)
    (z : E F) (J : Fin (F.k + 1) → (R2 →L[ℝ] R2)) :
    lawV F pd t z J - lawV F { pd with D := D' } t z J =
      pd.varpi * pd.psi0 * (dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
        dPu { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)) +
      pd.psi0 * ((dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
        dPC { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)) *
          Cdot F pd.psi0 pd.levFloor z J) := by
  have hcl : clampC F { pd with D := D' } z = clampC F pd z := rfl
  unfold lawV
  rw [hcl]
  field_simp
  ring

/-- The scalar estimate `|ϖ ψ a + ψ b d| ≤ (Φ Ψ K + Ψ K B) Δ` from bounds on each factor. -/
private theorem members_close_overTilt_aux_arith {ϖ ψ a b d Φ Ψ K B Δ : ℝ}
    (hΦ : |ϖ| ≤ Φ) (hΨ : |ψ| ≤ Ψ)
    (ha : |a| ≤ K * Δ)
    (hb : |b| ≤ K * Δ) (hd : |d| ≤ B) (hK : 0 ≤ K) (hΔ : 0 ≤ Δ) :
    |ϖ * ψ * a + ψ * (b * d)| ≤ (Φ * Ψ * K + Ψ * (K * B)) * Δ := by
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans hΦ
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans hΨ
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, add_mul]
  refine add_le_add ?_ ?_
  · calc |ϖ| * |ψ| * |a| ≤ Φ * Ψ * (K * Δ) :=
          mul_le_mul (mul_le_mul hΦ hΨ (abs_nonneg _) hΦ0) ha (abs_nonneg _) (by positivity)
      _ = Φ * Ψ * K * Δ := by ring
  · calc |ψ| * (|b| * |d|) ≤ Ψ * (K * Δ * B) :=
          mul_le_mul hΨ (mul_le_mul hb hd (abs_nonneg _) (by positivity)) (by positivity) hΨ0
      _ = Ψ * (K * B) * Δ := by ring

/-- After the crossing, two members of the family stay close. There are constants `K` and `M` such
that, for two runs that agree up to the common crossing `sv`, their histories differ by at most
`K |c₁.D - c₂.D|` while both humps last. The first history is also `M`-Lipschitz in time during its
hump. -/
theorem members_close_overTilt {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : Tower.TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (Γ : StepConsts k) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
    ∀ (T₁ T₂ : Tower.TowerData κ Pr) (c₁ c₂ : Tower.ControlMember Tower.flatScheme)
    (t₁ t₂ sv σv : ℝ),
      Tower.IsPartialRun T T₁ k c₁ βnext t₁ → T₁.BaseOK → StepFactsCore T T₁ k βnext c₁ t₁ Γ →
      (1 ≤ k → ∀ s ∈ Ico (T.t k) t₁, Tower.StageRecords Cg Cε T T₁ k s) →
      (∀ s ∈ Ioo (T.t k) t₁, (T₁.bg (k + 1) s).WellFormed) →
      Tower.IsPartialRun T T₂ k c₂ βnext t₂ → T₂.BaseOK → StepFactsCore T T₂ k βnext c₂ t₂ Γ →
      (1 ≤ k → ∀ s ∈ Ico (T.t k) t₂, Tower.StageRecords Cg Cε T T₂ k s) →
      (∀ s ∈ Ioo (T.t k) t₂, (T₂.bg (k + 1) s).WellFormed) →
      Crossed T₁ k sv → CrossSlope T₁ k sv σv → Crossed T₂ k sv → CrossSlope T₂ k sv σv →
      T₁.ofSlow k (sv + c₁.D) ≤ t₁ → T₂.ofSlow k (sv + c₂.D) ≤ t₂ →
      Tower.RunsAgreeUpTo T₁ T₂ k (T₁.ofSlow k sv) →
      T₂.varpiS k = T₁.varpiS k → T₂.psi0 (k + 1) = T₁.psi0 (k + 1) → T₂.manStart (k + 1) =
        T₁.manStart (k + 1) →
      0 < T₁.varpiS k →
      (∀ t ∈ Icc (T₁.ofSlow k sv) (T₁.ofSlow k (sv + min c₁.D c₂.D)),
        ‖historyOf T T₁ k βnext Γ.box.Tera t - historyOf T T₂ k βnext Γ.box.Tera t‖ ≤
          K * |c₁.D - c₂.D|) ∧
      (∀ t ∈ Icc (T₁.ofSlow k sv) (T₁.ofSlow k (sv + c₁.D)),
        ∀ t' ∈ Icc (T₁.ofSlow k sv) (T₁.ofSlow k (sv + c₁.D)),
        ‖historyOf T T₁ k βnext Γ.box.Tera t - historyOf T T₁ k βnext Γ.box.Tera t'‖ ≤
          M * |t - t'|) := by
  set F := frameOf T k βnext Γ.box.Tera
  by_cases hF : FrameOK F κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv _ _ hΓ₁
    exact absurd hΓ₁.frameOK hF
  by_cases hBOK : Γ.box.Valid
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv _ _ hΓ₁
    exact absurd hΓ₁.boxOK hBOK
  set S := Region F Γ.R Γ.γ Γ.c Γ.r₀
  obtain ⟨RJ, hRJ0, hJ, hLM⟩ := tower_field F κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF
  obtain ⟨Lφ, Mφ, _, _, hVreg⟩ := lawV_reg F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hF.R_nonneg hF.c_pos hRJ0
  obtain ⟨L, M, hL0, hM0, hfield⟩ := hLM Lφ Mφ
  obtain ⟨CG, hCG0, hCG⟩ := G_sub_le_of_laws F Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF
  have hΨ0 : 0 ≤ |Γ.box.psiHi| := abs_nonneg _
  obtain ⟨Bcd, Lcd, Lcl, hBcd, -, -, hCL⟩ :=
    lawV_reg_aux_closedLoop F (R := Γ.R) (γ := Γ.γ) (c := Γ.c) (r₀ := Γ.r₀) (RJ := RJ)
      (lam := Γ.box.levFloor)
      (Ψ := |Γ.box.psiHi|) Γ.box.Cfloor Γ.box.Chi hF.R_nonneg hRJ0 hBOK.lev hBOK.CC hΨ0
  obtain ⟨KP, hKP0, hKP⟩ :=
    members_close_overTilt_aux_lipD Γ.box.psiLo Γ.box.psiHi Γ.box.sigLo Γ.box.sigHi
    Γ.box.Dlo Γ.box.Dhi (-(|Γ.box.varpiHi| * |Γ.box.Tera|)) (|Γ.box.varpiHi| * |Γ.box.Tera|)
      Γ.box.Cfloor Γ.box.Chi
    hBOK.psi hBOK.psiHi hBOK.D hBOK.C
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 =
      CG * (|Γ.box.varpiHi| * |Γ.box.psiHi| * KP + |Γ.box.psiHi| * (KP * Bcd)) := ⟨_, rfl⟩
  have hE00 : 0 ≤ E0 := by rw [hE0]; positivity
  refine ⟨E0 * |Γ.box.Tera| * Real.exp (L * |Γ.box.Tera|), M,
    mul_nonneg (mul_nonneg hE00 (abs_nonneg _)) (Real.exp_pos _).le, hM0, ?_⟩
  intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv h₁ hB₁ hΓ₁ hrec₁ hwf₁ h₂ hB₂ hΓ₂ hrec₂ hwf₂ hx₁ hsl₁ hx₂ hsl₂
      hland₁ hland₂ hagree
    hϖeq hψeq hmaneq hϖpos
  have post₁ := run_solvesStagePost Cg Cε T T₁ k βnext c₁ t₁ Γ h₁ hB₁ hΓ₁ hrec₁ hwf₁
  have post₂ := run_solvesStagePost Cg Cε T T₂ k βnext c₂ t₂ Γ h₂ hB₂ hΓ₂ hrec₂ hwf₂
  have hofs : ∀ s, T₂.ofSlow k s = T₁.ofSlow k s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hϖeq, hmaneq]
  have hmono : ∀ s s', s ≤ s' → T₁.ofSlow k s ≤ T₁.ofSlow k s' := by
    intro s s' hss'; unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hϖpos.le; linarith
  have hD₁ : 0 < c₁.D := c₁.pos
  have hD₂ : 0 < c₂.D := c₂.pos
  have hsv0 : 0 < sv := hx₁.1
  set t0 := T₁.ofSlow k sv with ht0def
  set TE := T₁.ofSlow k (sv + min c₁.D c₂.D)
  have hman_t0 : T₁.manStart (k + 1) ≤ t0 := by
    rw [ht0def]; unfold Tower.TowerData.ofSlow; have := div_nonneg hsv0.le hϖpos.le; linarith
  have htk_man : T.t k < T₁.manStart (k + 1) := h₁.2.2.2.2.1
  have htk_t0 : T.t k ≤ t0 := htk_man.le.trans hman_t0
  have h0t0 : 0 ≤ t0 := hΓ₁.tk_nonneg.trans htk_t0
  have ht0TE : t0 ≤ TE := hmono _ _ (by have := lt_min hD₁ hD₂; linarith [this.le])
  have hTE₁ : TE ≤ T₁.ofSlow k (sv + c₁.D) := hmono _ _ (by linarith [min_le_left c₁.D c₂.D])
  have hTE₂ : TE ≤ T₂.ofSlow k (sv + c₂.D) := by
    rw [hofs]; exact hmono _ _ (by linarith [min_le_right c₁.D c₂.D])
  have hTEt₁ : TE ≤ t₁ := hTE₁.trans hland₁
  have hTEt₂ : TE ≤ t₂ := hTE₂.trans hland₂
  have ht₁era : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have hTEera : TE ≤ Γ.box.Tera := hTEt₁.trans ht₁era
  have hman₁ : T₁.manStart (k + 1) ≤ t₁ := hman_t0.trans (ht0TE.trans hTEt₁)
  have hman₂ : T₂.manStart (k + 1) ≤ t₂ := by rw [hmaneq]; exact hman_t0.trans (ht0TE.trans hTEt₂)
  set pd₁ := phaseDataOf T₁ k sv σv c₁.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor with hpd₁
  have hpd₂ : phaseDataOf T₂ k sv σv c₂.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor =
      { pd₁ with D := c₂.D } := by
    simp only [hpd₁, phaseDataOf, hψeq, hϖeq, hmaneq, hofs]
  have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
  have hin₁ : pd₁.InBox Γ.box := by
    refine ⟨hΓ₁.psi0 hman₁, hΓ₁.varpi hman₁, ⟨hΓ₁.manStart hman₁, hman₁.trans ht₁era⟩,
      ⟨h0t0, (ht0TE.trans hTEera).trans hTx⟩, hΓ₁.slope sv σv hx₁ (ht0TE.trans hTEt₁) hsl₁,
        hΓ₁.D, rfl, rfl, rfl⟩
  have hψbox := hΓ₁.psi0 hman₁
  have hϖbox := hΓ₁.varpi hman₁
  have hψabs : |T₁.psi0 (k + 1)| ≤ |Γ.box.psiHi| :=
    abs_le_abs hψbox.2 (by linarith [hBOK.psi, hψbox.1])
  have hϖabs : |T₁.varpiS k| ≤ |Γ.box.varpiHi| :=
    abs_le_abs hϖbox.2 (by linarith [hBOK.varpi, hϖbox.1])
  set Z₁ := historyOf T T₁ k βnext Γ.box.Tera
  set Z₂ := historyOf T T₂ k βnext Γ.box.Tera
  have hmemZ₁ : ∀ s ∈ Icc 0 t₁, Z₁ s ∈ S :=
    fun s hs ↦ hΓ₁.mem s hs (mem_closedBall_self hΓ₁.r_pos.le)
  have hmemZ₂ : ∀ s ∈ Icc 0 t₂, Z₂ s ∈ S :=
    fun s hs ↦ hΓ₂.mem s hs (mem_closedBall_self hΓ₂.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.tIn j := fun j hj ↦ by
    change T.tIn (min j (k + 1)) = T.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.tIn j ≤ T.t k := fun j hj ↦ by
    have := hF.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have hbase : T₁.base = T₂.base := h₁.1.base.trans h₂.1.base.symm
  have htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.tIn m = T.tIn m ∧ T.tIn m ≤ t0 := fun m hm1 hm ↦ by
    refine ⟨?_, (htInk m hm).trans htk_t0⟩
    change T₁.t (m - 1) = T.t (m - 1)
    exact (h₁.1.times (m - 1) (by omega)).1
  have hZeq : ∀ s ∈ Icc 0 t0, Z₁ s = Z₂ s :=
    historyOf_congr_of_agree T T₁ T₂ k βnext Γ.box.Tera t0 hagree hbase htin
  have hcont₁ : ContinuousOn Z₁ (Icc 0 t0) :=
    hΓ₁.cont.mono (Icc_subset_Icc_right (ht0TE.trans hTEt₁))
  have hhist : ∀ s ∈ Icc 0 t0, Z₁ s ∈ S :=
    fun s hs ↦ hmemZ₁ s ⟨hs.1, hs.2.trans (ht0TE.trans hTEt₁)⟩
  have hHist : HistOK F κ Pr Z₁ t0 Γ.R :=
    members_close_overTilt_aux_histOK F hΓ₁.histOK fun n hn ↦ by
      rw [hFtIn n hn]; exact (htInk n hn).trans htk_t0
  have adm₁ : ∀ T', T' ≤ t₁ → Kit.VolterraAdm 0 t0 T' Z₁ S Z₁ := fun T' hT' ↦
    ⟨fun s _ ↦ rfl, hΓ₁.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hmemZ₁ s ⟨h0t0.trans hs.1, hs.2.trans hT'⟩⟩
  have adm₂ : Kit.VolterraAdm 0 t0 TE Z₁ S Z₂ :=
    ⟨fun s hs ↦ (hZeq s hs).symm, hΓ₂.cont.mono (Icc_subset_Icc_right hTEt₂),
      fun s hs ↦ hmemZ₂ s ⟨h0t0.trans hs.1, hs.2.trans hTEt₂⟩⟩
  have hVF : Kit.IsVolterraField (G F κ Pr (lawV F pd₁)) 0 t0 TE Z₁ S L M :=
    hfield (lawV F pd₁) (hVreg pd₁ hin₁) t0 TE Z₁ h0t0 ht0TE hTEera hcont₁ hhist hHist
  have hε : ∀ t ∈ Icc t0 TE, ‖G F κ Pr (lawV F pd₁) t Z₂ -
      G F κ Pr (lawV F { pd₁ with D := c₂.D }) t Z₂‖ ≤
      E0 * |c₁.D - c₂.D| := by
    intro t ht
    refine (hCG t0 TE Z₁ Z₂ h0t0 ht0TE hTEera hcont₁ hhist hHist adm₂ _ _ t ht).trans ?_
    have hz : Z₂ t ∈ S := adm₂.mem t ht
    have hJt : siteGrads F κ Pr Z₂ t ∈ closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ :=
      hJ t0 TE Z₁ Z₂ h0t0 ht0TE hTEera hcont₁ hhist hHist adm₂ t ht
    obtain ⟨hCdb, hclmem⟩ := (hCL (T₁.psi0 (k + 1)) hψabs).1 (Z₂ t) hz _ hJt
    have hcl : clampC F pd₁ (Z₂ t) ∈ Icc Γ.box.Cfloor Γ.box.Chi := hclmem
    have htera : t ∈ Icc 0 Γ.box.Tera := ⟨h0t0.trans ht.1, ht.2.trans hTEera⟩
    have ht0era : t0 ∈ Icc 0 Γ.box.Tera := ⟨h0t0, ht0TE.trans hTEera⟩
    have hu : T₁.varpiS k * (t - t0) ∈
        Icc (-(|Γ.box.varpiHi| * |Γ.box.Tera|)) (|Γ.box.varpiHi| * |Γ.box.Tera|) := by
      have h1 : |T₁.varpiS k * (t - t0)| ≤ |Γ.box.varpiHi| * |Γ.box.Tera| := by
        rw [abs_mul]
        refine mul_le_mul hϖabs ?_ (abs_nonneg _) (abs_nonneg _)
        rw [abs_le]; constructor <;>
            nlinarith [htera.1, htera.2, ht0era.1, ht0era.2, abs_nonneg Γ.box.Tera,
          le_abs_self Γ.box.Tera]
      exact ⟨(abs_le.mp h1).1, (abs_le.mp h1).2⟩
    obtain ⟨hPu, hPC⟩ :=
      hKP (T₁.psi0 (k + 1)) hψbox σv (hΓ₁.slope sv σv hx₁ (ht0TE.trans hTEt₁) hsl₁) c₁.D hΓ₁.D
      c₂.D hΓ₂.D _ hu _ hcl
    have hPu' : |dPu pd₁ (pd₁.varpi * (t - pd₁.tCross)) (clampC F pd₁ (Z₂ t)) -
        dPu { pd₁ with D := c₂.D } (pd₁.varpi * (t - pd₁.tCross)) (clampC F pd₁ (Z₂ t))| ≤
          KP * |c₁.D - c₂.D| := hPu
    have hPC' : |dPC pd₁ (pd₁.varpi * (t - pd₁.tCross)) (clampC F pd₁ (Z₂ t)) -
        dPC { pd₁ with D := c₂.D } (pd₁.varpi * (t - pd₁.tCross)) (clampC F pd₁ (Z₂ t))| ≤
          KP * |c₁.D - c₂.D| := hPC
    have hCdb' : |Cdot F pd₁.psi0 pd₁.levFloor (Z₂ t) (siteGrads F κ Pr Z₂ t)| ≤ Bcd := hCdb
    have hϖ' : |pd₁.varpi| ≤ |Γ.box.varpiHi| := hϖabs
    have hψ' : |pd₁.psi0| ≤ |Γ.box.psiHi| := hψabs
    have hne : pd₁.varpi ≠ 0 := hϖpos.ne'
    have key := members_close_overTilt_aux_arith hϖ' hψ' hPu' hPC' hCdb' hKP0
        (abs_nonneg (c₁.D - c₂.D))
    unfold Fψ
    rw [members_close_overTilt_aux_lawV_sub F pd₁ hne c₂.D]
    exact (mul_le_mul_of_nonneg_left key hCG0).trans (le_of_eq (by rw [hE0]; ring))
  have hf₁' : ∀ t ∈ Ioo t0 TE, HasDerivAt Z₁ (G F κ Pr (lawV F pd₁) t Z₁) t := fun t ht ↦
    post₁.overTilt sv σv hman₁ hx₁ hsl₁ t ⟨ht.1, lt_min (ht.2.trans_le hTEt₁) (ht.2.trans_le hTE₁)⟩
  have hf₂' : ∀ t ∈ Ioo t0 TE, HasDerivAt Z₂ (G F κ Pr (lawV F { pd₁ with D := c₂.D }) t Z₂) t :=
    fun t ht ↦ by
    have h := post₂.overTilt sv σv hman₂ hx₂ hsl₂ t
      ⟨by rw [hofs]; exact ht.1, lt_min (ht.2.trans_le hTEt₂) (ht.2.trans_le hTE₂)⟩
    rw [hpd₂] at h
    exact h
  have hε0 : 0 ≤ E0 * |c₁.D - c₂.D| := mul_nonneg hE00 (abs_nonneg _)
  have hdist := volterra_dist_le_of_Ioo (G₁ := G F κ Pr (lawV F pd₁))
      (G₂ := G F κ Pr (lawV F { pd₁ with D := c₂.D }))
    (a := 0) (t₀ := t0) (T := TE) (h := Z₁) (S := S) (L := L) (ε := E0 * |c₁.D - c₂.D|)
      (f₁ := Z₁) (f₂ := Z₂)
    h0t0 hL0 hε0 hVF.lipschitz (adm₁ TE hTEt₁) adm₂ hε hf₁' hf₂'
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · refine (hdist t ht).trans ?_
    have h1 : t - t0 ≤ |Γ.box.Tera| := by
      have : t - t0 ≤ Γ.box.Tera := by linarith [ht.2, hTEera, h0t0]
      exact this.trans (le_abs_self _)
    have h2 : Real.exp (L * (t - t0)) ≤ Real.exp (L * |Γ.box.Tera|) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hL0)
    calc E0 * |c₁.D - c₂.D| * (t - t0) * Real.exp (L * (t - t0))
        ≤ E0 * |c₁.D - c₂.D| * |Γ.box.Tera| * Real.exp (L * |Γ.box.Tera|) := by gcongr
      _ = E0 * |Γ.box.Tera| * Real.exp (L * |Γ.box.Tera|) * |c₁.D - c₂.D| := by ring
  · have hT1t₁ : T₁.ofSlow k (sv + c₁.D) ≤ t₁ := hland₁
    have ht0T1 : t0 ≤ T₁.ofSlow k (sv + c₁.D) := hmono _ _ (by linarith)
    have hT1era : T₁.ofSlow k (sv + c₁.D) ≤ Γ.box.Tera := hT1t₁.trans ht₁era
    have hVF1 : Kit.IsVolterraField (G F κ Pr (lawV F pd₁)) 0 t0
        (T₁.ofSlow k (sv + c₁.D)) Z₁ S L M :=
      hfield (lawV F pd₁) (hVreg pd₁ hin₁) t0 _ Z₁ h0t0 ht0T1 hT1era hcont₁ hhist hHist
    have hbd : ∀ t ∈ Ioo t0 (T₁.ofSlow k (sv + c₁.D)), ‖G F κ Pr (lawV F pd₁) t Z₁‖ ≤
        M := fun t ht ↦
      hVF1.bounded Z₁ (adm₁ _ hT1t₁) t ⟨ht.1.le, ht.2.le⟩
    have hder : ∀ t ∈ Ioo t0 (T₁.ofSlow k (sv + c₁.D)),
        HasDerivAt Z₁ (G F κ Pr (lawV F pd₁) t Z₁) t := by
      intro t ht
      have hlt : t < min t₁ (T₁.ofSlow k (sv + c₁.D)) := lt_min (ht.2.trans_le hT1t₁) ht.2
      exact post₁.overTilt sv σv hman₁ hx₁ hsl₁ t ⟨ht.1, hlt⟩
    have hcT : ContinuousOn Z₁ (Icc t0 (T₁.ofSlow k (sv + c₁.D))) :=
      hΓ₁.cont.mono (Icc_subset_Icc h0t0 hT1t₁)
    exact members_close_overTilt_aux_lipT hcT hder hbd

/-- From `tIn (k + 1)` on, `T'.whatD (k + 1) t` is the `(1, 0)` entry of the propagator of the
newest layer in the history. -/
theorem whatD_eq_coord {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext horizon t : ℝ)
    (ht : T.tIn (k + 1) ≤ t) (htin : T'.tIn (k + 1) = T.tIn (k + 1)) :
    T'.whatD (k + 1) t =
      (YROf (frameOf T k βnext horizon) (historyOf T T' k βnext horizon) (Fin.last k) t)
      (e 0) 1 := by
  simp only [YROf, historyOf, Tower.TowerData.whatD, Fin.val_last, max_eq_left ht, htin]

/-- The `(1, 0)` entry of a layer propagator is `1`-Lipschitz in the state. -/
theorem coord_sub_le (F : Frame) (z z' : E F) (i : Fin (F.k + 1)) :
    |((z.2.2 i).2.2 (e 0)) 1 - ((z'.2.2 i).2.2 (e 0)) 1| ≤ ‖z - z'‖ := by
  have hA : ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ ≤ ‖z - z'‖ := (lawW_reg_aux_comp_lip F z z' i).2.2.2
  have h1 : ((z.2.2 i).2.2 (e 0)) 1 - ((z'.2.2 i).2.2 (e 0)) 1 =
      (((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 1 := by
    rfl
  rw [h1]
  calc |(((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 1| ≤ ‖((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (((z.2.2 i).2.2 - (z'.2.2 i).2.2) (e 0)) 1
    _ ≤ ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖(z.2.2 i).2.2 - (z'.2.2 i).2.2‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]
    _ ≤ ‖z - z'‖ := hA

/-- Converting slow times back to real time: `ofSlow (sv + D₁) - ofSlow (sv + D₂)` is
`(D₁ - D₂) / varpiS k`. -/
theorem ofSlow_sub {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ) (sv D₁ D₂ : ℝ) :
    T'.ofSlow k (sv + D₁) - T'.ofSlow k (sv + D₂) = (D₁ - D₂) / T'.varpiS k := by
  unfold Tower.TowerData.ofSlow; ring

/-- A full stage run has not landed before its stage end `T'.t (k + 1)`. -/
theorem notLandedBefore_of_isStageRun {κ : ℝ} {Pr : Profiles} (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (βnext : ℝ)
    (hrun : T.IsStageRun Tower.flatScheme T' k c βnext) :
    NotLandedBefore T' k c (T'.t (k + 1)) := by
  obtain ⟨ψref, hinit, _, hexc⟩ := hrun.manoeuvre
  have hϖ := Tower.isPartialRun_of_isStageRun_aux_varpi T' k c.D ψref hinit hexc
  obtain ⟨sv₀, σv₀, hsv, hlt, heq, -, -, hSD⟩ := hexc
  have hx₀ : Crossed T' k sv₀ := ⟨hsv, hlt, heq⟩
  intro sv hx
  rw [crossed_unique T' k hx hx₀, ← hSD]
  unfold Tower.TowerData.ofSlow Tower.TowerData.slow
  unfold Tower.TowerData.varpiS at hϖ ⊢
  rw [mul_div_cancel_left₀ _ hϖ]
  linarith

section Join
variable (F : Frame) (κ : ℝ) (Pr : Profiles)

/-- Two states agree below the newest layer: same stirrer angle, same base vorticity and the same
data on every layer `i` with `i + 1 ≤ k`. -/
@[expose] def LowerEq (z w : E F) : Prop :=
  z.1 = w.1 ∧ z.2.1 = w.2.1 ∧ ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → z.2.2 i = w.2.2 i

/-- The state with the stirrer angle, base vorticity and lower layers of `w` and the newest layer of
`z`. -/
@[expose] def lowerMerge (w z : E F) : E F :=
  (w.1, w.2.1, fun i ↦ if i.val + 1 ≤ F.k then w.2.2 i else z.2.2 i)

/-- If two paths agree below the newest layer up to time `t`, then their tower fields agree on every
layer below the newest one, in temperature, vorticity and velocity. -/
theorem G_lower_congr_aux_fields (t : ℝ) (Z W : ℝ → E F) (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n)
    (hlow : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    ∀ n, n ≤ F.k → ∀ s ∈ Icc (F.tIn n) t,
      (fieldOf F κ Pr Z n).th s = (fieldOf F κ Pr W n).th s ∧ (fieldOf F κ Pr Z n).om s =
        (fieldOf F κ Pr W n).om s ∧
      (fieldOf F κ Pr Z n).u s = (fieldOf F κ Pr W n).u s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn s hs
  have hs0 : s ∈ Icc 0 t := ⟨(htIn0 n (by omega)).trans hs.1, hs.2⟩
  rcases n with _ | n
  · rw [(fieldOf_succ F κ Pr Z 0 (Nat.succ_pos _)).2.1,
        (fieldOf_succ F κ Pr W 0 (Nat.succ_pos _)).2.1]
    obtain ⟨h1, h2, -⟩ := hlow s hs0
    refine ⟨?_, ?_, ?_⟩
    · change (fun x ↦ F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (Z s).1) x) *
          Pr.χ0 (Tower.rot (-(Z s).1) x)) =
        fun x ↦ F.base.Theta0 * Real.sin (inner ℝ (F.base.N0 • frameE2 (W s).1) x) *
          Pr.χ0 (Tower.rot (-(W s).1) x)
      rw [h1]
    · change (fun x ↦ curl2 (perpGrad (fun y ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) y) * Pr.χ0 (Tower.rot (-(Z s).1) y))) x) =
        fun x ↦ curl2 (perpGrad (fun y ↦ -((W s).2.1 / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (W s).1) y) * Pr.χ0 (Tower.rot (-(W s).1) y))) x
      rw [h1, h2]
    · change (fun x ↦ perpGrad (fun y ↦ -((Z s).2.1 / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (Z s).1) y) * Pr.χ0 (Tower.rot (-(Z s).1) y)) x) =
        fun x ↦ perpGrad (fun y ↦ -((W s).2.1 / F.base.N0 ^ 2) *
          Real.cos (inner ℝ (F.base.N0 • frameE2 (W s).1) y) * Pr.χ0 (Tower.rot (-(W s).1) y)) x
      rw [h1, h2]
  · have hn' : n < F.k + 1 := by omega
    obtain ⟨eZ, -, hThZ, hUZ, hOmZ⟩ := fieldOf_succ F κ Pr Z n hn'
    obtain ⟨eW, -, hThW, hUW, hOmW⟩ := fieldOf_succ F κ Pr W n hn'
    have hagree : ∀ s' ∈ Icc (F.tIn (n + 1)) s, ∀ i ∈ Finset.range (n + 1),
        (fieldOf F κ Pr Z i).th s' = (fieldOf F κ Pr W i).th s' ∧
        (fieldOf F κ Pr Z i).om s' = (fieldOf F κ Pr W i).om s' ∧
        (fieldOf F κ Pr Z i).u s' = (fieldOf F κ Pr W i).u s' := fun s' hs' i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      exact ih i hi' (by omega) s' ⟨(hmono i (n + 1) hi'.le).trans hs'.1, hs'.2.trans hs.2⟩
    have hB : BgAgree (bg0 F κ Pr Z (n + 1)) (bg0 F κ Pr W (n + 1)) s := by
      refine ⟨show F.tIn (n + 1) = F.tIn (n + 1) from rfl, show F.frame (n + 1) =
          F.frame (n + 1) from rfl,
        show Tower.TowerData.entryXOf (n + 1) = Tower.TowerData.entryXOf (n + 1) from rfl,
        fun s' hs' ↦ ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩⟩
      · rw [hThZ, hThW]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).1]
      · rw [hUZ, hUW]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).2.2]
      · rw [hOmZ, hOmW]; exact Finset.sum_congr rfl fun i hi ↦ by rw [(hagree s' hs' i hi).2.1]
    have h0 : ∀ s' ∈ Icc (F.tIn (n + 1)) s, s' ∈ Icc 0 t := fun s' hs' ↦
      ⟨(htIn0 (n + 1) (by omega)).trans hs'.1, hs'.2.trans hs.2⟩
    have hcomp : ∀ s' ∈ Icc (F.tIn (n + 1)) s, (Z s').2.2 ⟨n, hn'⟩ = (W s').2.2 ⟨n, hn'⟩ :=
      fun s' hs' ↦
      (hlow s' (h0 s' hs')).2.2 ⟨n, hn'⟩ (by simpa using hn)
    have hD : KinAgree (F.tIn (n + 1)) (kinOf F Z ⟨n, hn'⟩) (kinOf F W ⟨n, hn'⟩) s := by
      refine ⟨fun s' hs' ↦ ?_, fun s' hs' s'' hs'' ↦ ⟨?_, ?_⟩⟩
      · change ((Z s').2.2 ⟨n, hn'⟩).1 = ((W s').2.2 ⟨n, hn'⟩).1
        rw [hcomp s' hs']
      · change (YOf F Z ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F Z ⟨n, hn'⟩ s'')) =
          (YOf F W ⟨n, hn'⟩ s').comp (Ring.inverse (YOf F W ⟨n, hn'⟩ s''))
        simp only [YOf, hcomp s' hs', hcomp s'' hs'']
      · change (YROf F Z ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F Z ⟨n, hn'⟩ s'')) =
          (YROf F W ⟨n, hn'⟩ s').comp (Ring.inverse (YROf F W ⟨n, hn'⟩ s''))
        simp only [YROf, hcomp s' hs', hcomp s'' hs'']
    have key := raw_fields_congr Pr (F.P (n + 1)) κ (F.Nof n) _ _ _ _ s hB hD hs.1 s ⟨hs.1, le_rfl⟩
    rw [eZ, eW]
    exact ⟨key.1, key.2.2.2.1, key.2.2.2.2⟩

/-- Under the window law the newest layer does not feed back. If two paths agree below the newest
layer on `[0, t]`, then so do their tower fields at `t`. -/
private theorem G_lower_congr (t : ℝ) (Z W : ℝ → E F) (htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m)
    (hmono : ∀ j n : ℕ, j ≤ n → F.tIn j ≤ F.tIn n) (hle : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t)
    (hZW : ∀ s ∈ Icc 0 t, LowerEq F (Z s) (W s)) :
    LowerEq F (G F κ Pr (lawW F) t Z) (G F κ Pr (lawW F) t W) := by
  have ht0 : 0 ≤ t := (htIn0 0 (Nat.zero_le _)).trans (hle 0 (Nat.zero_le _))
  have hf := G_lower_congr_aux_fields F κ Pr t Z W htIn0 hmono hZW
  obtain ⟨hψt, _, hlt⟩ := hZW t ⟨ht0, le_rfl⟩
  have htm : ∀ m, m ≤ F.k + 1 → t ∈ Icc (F.tIn m) t := fun m hm ↦ ⟨hle m hm, le_rfl⟩
  have hJ : ∀ i : Fin (F.k + 1), i.val < F.k → siteGrads F κ Pr Z t i = siteGrads F κ Pr W t i := by
    intro i hi
    change fderiv ℝ ((fieldOf F κ Pr Z i.val).u t) 0 = fderiv ℝ ((fieldOf F κ Pr W i.val).u t) 0
    rw [(hf i.val (by omega) t (htm i.val (by omega))).2.2]
  have hxi : parentXi F (Z t) = parentXi F (W t) := by
    unfold parentXi
    split_ifs with hk
    · rw [hψt]
    · rw [hlt ⟨F.k - 1, by omega⟩ (by simp; omega)]
  have hsum : sumOlder F (siteGrads F κ Pr Z t) = sumOlder F (siteGrads F κ Pr W t) := by
    unfold sumOlder
    exact Finset.sum_congr rfl fun i hi ↦ hJ i (Finset.mem_filter.1 hi).2
  have hFψ : Fψ F κ Pr (lawW F) Z t = Fψ F κ Pr (lawW F) W t := by
    change lawW F t (Z t) (siteGrads F κ Pr Z t) = lawW F t (W t) (siteGrads F κ Pr W t)
    simp only [lawW, lawWdir, hxi, hsum]
  have hU : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k →
      Ufull F κ Pr (lawW F) Z (i.val + 1) t = Ufull F κ Pr (lawW F) W (i.val + 1) t := by
    intro i hi
    obtain ⟨-, -, -, hUZ, -⟩ := fieldOf_succ F κ Pr Z i.val i.isLt
    obtain ⟨-, -, -, hUW, -⟩ := fieldOf_succ F κ Pr W i.val i.isLt
    funext x
    simp only [Ufull, hFψ, hUZ t x, hUW t x]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      congrFun (hf j (by have := Finset.mem_range.1 hj; omega) t
        (htm j (by have := Finset.mem_range.1 hj; omega))).2.2 x
  have hTh : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → ∀ s ∈ Icc (F.tIn (i.val + 1)) t,
      (bg0 F κ Pr Z (i.val + 1)).Th s = (bg0 F κ Pr W (i.val + 1)).Th s := by
    intro i hi s hs
    obtain ⟨-, -, hThZ, -, -⟩ := fieldOf_succ F κ Pr Z i.val i.isLt
    obtain ⟨-, -, hThW, -, -⟩ := fieldOf_succ F κ Pr W i.val i.isLt
    funext x
    rw [hThZ, hThW]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      rw [(hf j (by omega) s ⟨(hmono j (i.val + 1) hj'.le).trans hs.1, hs.2⟩).1]
  have hAf : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k →
      (bg0 F κ Pr Z (i.val + 1)).Aflat = (bg0 F κ Pr W (i.val + 1)).Aflat := by
    intro i hi
    change ‖(bg0 F κ Pr Z (i.val + 1)).G (F.tIn (i.val + 1))‖ =
        ‖(bg0 F κ Pr W (i.val + 1)).G (F.tIn (i.val + 1))‖
    unfold Layer.Background.G
    rw [hTh i hi (F.tIn (i.val + 1)) ⟨le_rfl, hle _ (by omega)⟩]
  refine ⟨hFψ,
      by change κ * F.base.A0 * Real.sin (Z t).1 =
          κ * F.base.A0 * Real.sin (W t).1; rw [hψt], fun i hi ↦ ?_⟩
  have hZi := hlt i hi
  have hX : XtOf F Z i t = XtOf F W i t := by change ((Z t).2.2 i).1 = ((W t).2.2 i).1; rw [hZi]
  have hY : YOf F Z i t = YOf F W i t := by change ((Z t).2.2 i).2.1 = ((W t).2.2 i).2.1; rw [hZi]
  have hR : YROf F Z i t = YROf F W i t := by change ((Z t).2.2 i).2.2 = ((W t).2.2 i).2.2; rw [hZi]
  have hGt : (bg0 F κ Pr Z (i.val + 1)).G t = (bg0 F κ Pr W (i.val + 1)).G t := by
    unfold Layer.Background.G; rw [hTh i hi t (htm _ (by omega))]
  have ha : aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t =
      aCoef (bg0 F κ Pr W (i.val + 1)) (XtOf F W i) t := by
    simp only [aCoef, Layer.xiN, hX, hGt, hAf i hi]
  have hb : bCoef (XtOf F Z i) t = bCoef (XtOf F W i) t := by simp only [bCoef, Layer.xiN, hX]
  have hσ : (bg0 F κ Pr Z (i.val + 1)).sigma κ = (bg0 F κ Pr W (i.val + 1)).sigma κ := by
    simp only [Layer.Background.sigma, hAf i hi]
  change (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (Ufull F κ Pr (lawW F) Z (i.val + 1)) t (XtOf F Z i t),
      (fderiv ℝ (Ufull F κ Pr (lawW F) Z (i.val + 1) t) 0).comp (YOf F Z i t),
      ((bg0 F κ Pr Z (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr Z (i.val + 1)) (XtOf F Z i) t) (bCoef (XtOf F Z i) t)).comp
            (YROf F Z i t)) =
    (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (Ufull F κ Pr (lawW F) W (i.val + 1)) t
      (XtOf F W i t),
      (fderiv ℝ (Ufull F κ Pr (lawW F) W (i.val + 1) t) 0).comp (YOf F W i t),
      ((bg0 F κ Pr W (i.val + 1)).sigma κ •
          ampGen (aCoef (bg0 F κ Pr W (i.val + 1)) (XtOf F W i) t) (bCoef (XtOf F W i) t)).comp
            (YROf F W i t))
  rw [local_step_repack_core_aux_truncField _ _ _ _ t _ (hU i hi), hX, hU i hi, hY, hσ, ha, hb, hR]

/-- Merging a state with itself gives the state back. -/
theorem window_join_aux_self (z : E F) : lowerMerge F z z = z := by
  unfold lowerMerge
  simp only [ite_self]

/-- `lowerMerge F w z` agrees with `w` below the newest layer. -/
theorem window_join_aux_lower (w z : E F) : LowerEq F w (lowerMerge F w z) :=
  ⟨rfl, rfl, fun i hi ↦ by
    change w.2.2 i = if i.val + 1 ≤ F.k then w.2.2 i else z.2.2 i
    rw [ite_eq_left hi]⟩

/-- `lowerMerge` only reads the lower part of its first argument. -/
theorem window_join_aux_congr {a b : E F} (h : LowerEq F a b) (c : E F) :
    lowerMerge F a c = lowerMerge F b c := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold lowerMerge
  rw [h1, h2]
  congr 1; congr 1
  funext i
  split_ifs with hi
  · rw [h3 i hi]
  · rfl

/-- `lowerMerge` with a fixed newest layer is `1`-Lipschitz in the lower part. -/
theorem window_join_aux_norm (a b c : E F) : ‖lowerMerge F a c - lowerMerge F b c‖ ≤ ‖a - b‖ := by
  have h1 : ‖(lowerMerge F a c - lowerMerge F b c).1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.fst_sub]
    exact norm_fst_le (a - b)
  have h2 : ‖(lowerMerge F a c - lowerMerge F b c).2.1‖ ≤ ‖a - b‖ := by
    simp only [lowerMerge, Prod.snd_sub, Prod.fst_sub]
    exact (norm_fst_le (a - b).2).trans (norm_snd_le (a - b))
  have h3 : ‖(lowerMerge F a c - lowerMerge F b c).2.2‖ ≤ ‖a - b‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    simp only [lowerMerge, Prod.snd_sub, Pi.sub_apply]
    split_ifs with hi
    · calc ‖a.2.2 i - b.2.2 i‖ = ‖(a - b).2.2 i‖ := by simp
        _ ≤ ‖(a - b).2.2‖ := norm_le_pi_norm _ i
        _ ≤ ‖(a - b).2‖ := norm_snd_le _
        _ ≤ ‖a - b‖ := norm_snd_le _
    · simp
  calc ‖lowerMerge F a c - lowerMerge F b c‖
      = max ‖(lowerMerge F a c - lowerMerge F b c).1‖
        (max ‖(lowerMerge F a c - lowerMerge F b c).2.1‖
          ‖(lowerMerge F a c - lowerMerge F b c).2.2‖) := by rw [Prod.norm_def, Prod.norm_def]
    _ ≤ ‖a - b‖ := max_le h1 (max_le h2 h3)

/-- During the window the lower layers ignore the newest one. If `Z` solves the tower equation with
the window law, `W` solves the equations of the stirrer angle, base and lower layers, and both come
from the same history, then `Z` and `W` agree below the newest layer on `[0, T']`. -/
theorem window_join (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κ T R γ c r₀)
    (t₀ T' : ℝ) (h Z W : ℝ → E F) (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F κ Pr h t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hWz : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) (fun s ↦ lowerMerge F (W s) (Z s)))
    (hZ' : ∀ t ∈ Ioo t₀ T', HasDerivAt Z (G F κ Pr (lawW F) t Z) t)
    (hWψ : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).1) (G F κ Pr (lawW F) t W).1 t)
    (hWΩ : ∀ t ∈ Ioo t₀ T', HasDerivAt (fun s ↦ (W s).2.1) (G F κ Pr (lawW F) t W).2.1 t)
    (hWL : ∀ i : Fin (F.k + 1), i.val + 1 ≤ F.k → ∀ t ∈ Ioo t₀ T',
      HasDerivAt (fun s ↦ (W s).2.2 i) ((G F κ Pr (lawW F) t W).2.2 i) t) :
    ∀ s ∈ Icc 0 T', LowerEq F (Z s) (W s) := by
  set Wz : ℝ → E F := fun s ↦ lowerMerge F (W s) (Z s)
  set Gz : ℝ → (ℝ → E F) → E F :=
    fun t f ↦ lowerMerge F (G F κ Pr (lawW F) t f) (G F κ Pr (lawW F) t Z)
  obtain ⟨RJ, hRJ0, -, hfield⟩ := tower_field F κ Pr T R γ c r₀ hF
  obtain ⟨Lφ, Mφ, -, -, hlaw⟩ := lawW_reg F T R γ c r₀ hF.R_nonneg hF.c_pos hRJ0
  obtain ⟨L, M, -, -, hVF⟩ := hfield Lφ Mφ
  have hV := hVF (lawW F) hlaw t₀ T' h ht₀ hT' hT hh hhR hH
  have hlip : ∀ f g : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) g → ∀ t ∈ Icc t₀ T', ∀ C : ℝ,
      (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖Gz t f - Gz t g‖ ≤ L * C := fun f g hf hg t ht C hC ↦
    (window_join_aux_norm F _ _ _).trans (hV.lipschitz f g hf hg t ht C hC)
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hWz' : ∀ t ∈ Ioo t₀ T', HasDerivAt Wz (Gz t Wz) t := by
    intro t ht
    have hd : HasDerivAt Wz (lowerMerge F (G F κ Pr (lawW F) t W) (G F κ Pr (lawW F) t Z)) t := by
      refine (hWψ t ht).prodMk ((hWΩ t ht).prodMk (hasDerivAt_pi.2 fun i ↦ ?_))
      by_cases hi : i.val + 1 ≤ F.k
      · simp only [hi, ite_true]
        exact hWL i hi t ht
      · simp only [hi, ite_false]
        exact ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
          (ContinuousLinearMap.snd ℝ ℝ _))).hasFDerivAt.comp_hasDerivAt t (hZ' t ht)
    have hcg : LowerEq F (G F κ Pr (lawW F) t W) (G F κ Pr (lawW F) t Wz) :=
      G_lower_congr F κ Pr t W Wz htIn0 hF.tIn_mono (fun n hn ↦ (hH.tIn_le n hn).trans ht.1.le)
        (fun s _ ↦ window_join_aux_lower F (W s) (Z s))
    have e : lowerMerge F (G F κ Pr (lawW F) t W) (G F κ Pr (lawW F) t Z) = Gz t Wz :=
      window_join_aux_congr F hcg _
    exact e ▸ hd
  have hZz' : ∀ t ∈ Ioo t₀ T', HasDerivAt Z (Gz t Z) t := fun t ht ↦ by
    have e : Gz t Z = G F κ Pr (lawW F) t Z := window_join_aux_self F _
    rw [e]; exact hZ' t ht
  have huniq := volterra_unique_of_Ioo (a := 0) ht₀ hlip hWz hZ hWz' hZz'
  intro s hs
  have hEq : lowerMerge F (W s) (Z s) = Z s := huniq s hs
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [← hEq]; rfl
  · rw [← hEq]; rfl
  · conv_lhs => rw [← hEq]
    change (if i.val + 1 ≤ F.k then (W s).2.2 i else (Z s).2.2 i) = (W s).2.2 i
    rw [ite_eq_left hi]

end Join

end Tower
end Evolution
end BoussinesqBlowup
