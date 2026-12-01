/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns.SolvesStage
import BoussinesqBlowup.StageStep.WindowKit
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.Evolution.MemberRuns.PostCrossing.StageEquations

/-!
# Agreement of members before the crossing

Two members of the stage family agree up to the crossing, and their crossing data coincide
(`members_agree_preCrossing`): on each phase interval two runs that solve the tower system with the
same law and agree at its start have the same history and rate (`members_agree_aux_phase`). So the
run before the crossing does not depend on the member (`preCrossing_indep_upTo`). The stage
equations after the crossing are in
`EulerBlowup.Evolution.MemberRuns.PostCrossing.StageEquations`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer
open BoussinesqBlowup.Evolution.Tower (PhaseData PhaseBox slowOf svOf)

/-- Two runs whose histories and rates agree up to `τ` agree up to `τ` as runs. -/
theorem members_agree_aux_agree {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g)
    (k : ℕ) (pn : LayerParams) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    (Γ : StepConsts k)
    {Λ₁ : ℝ} (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k
      c₁ pn.β Λ₁ pn.aPrev t₁) (hΓ₁ : StepFactsFrame Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    {Λ₂ : ℝ} (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂) (hΓ₂ : StepFactsFrame Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (dict₁ : (∀ s ∈ Icc 0 t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).Gam s =
            fun x ↦ T₁.pl.θL 0 s (x + T₁.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).om s =
            fun x ↦ T₁.pl.omL 0 s (x + T₁.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).v s =
            fun x ↦ T₁.pl.uL 0 s (x + T₁.nodeRel 0 s))) ∧
      (∀ s ∈ Icc 0 t₁, ∀ y, T₁.vSt s y =
        vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) s y ∧
        T₁.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₁ b k pn Γ.box.Tera)
          (rateHist T₁) s y) ∧
      (∀ n, n + 1 ≤ k → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).Gam s =
            fun x ↦ T₁.pl.θL (n + 1) s (x + T₁.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).om s =
            fun x ↦ T₁.pl.omL (n + 1) s (x + T₁.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).v s =
            fun x ↦ T₁.pl.uL (n + 1) s (x + T₁.nodeRel (n + 1) s))))
    (dict₂ : (∀ s ∈ Icc 0 t₂,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).Gam s =
            fun x ↦ T₂.pl.θL 0 s (x + T₂.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).om s =
            fun x ↦ T₂.pl.omL 0 s (x + T₂.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).v s =
            fun x ↦ T₂.pl.uL 0 s (x + T₂.nodeRel 0 s))) ∧
      (∀ s ∈ Icc 0 t₂, ∀ y, T₂.vSt s y =
        vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) s y ∧
        T₂.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₂ b k pn Γ.box.Tera)
          (rateHist T₂) s y) ∧
      (∀ n, n + 1 ≤ k → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₂,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).Gam s =
            fun x ↦ T₂.pl.θL (n + 1) s (x + T₂.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).om s =
            fun x ↦ T₂.pl.omL (n + 1) s (x + T₂.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).v s =
            fun x ↦ T₂.pl.uL (n + 1) s (x + T₂.nodeRel (n + 1) s))))
    (τ : ℝ) (hτ₁ : τ ≤ t₁) (hτ₂ : τ ≤ t₂) (htk : T.pl.t k ≤ τ)
    (hZ : ∀ s ∈ Icc 0 τ, historyOf T T₁ b k pn Γ.box.Tera s = historyOf T T₂ b k pn Γ.box.Tera s)
    (hυ : ∀ s ∈ Icc 0 τ, rateHist T₁ s = rateHist T₂ s)
    (hms : T₁.pl.manStart (k + 1) ≤ τ ∨ T₂.pl.manStart (k + 1) ≤ τ → T₁.pl.manStart (k + 1) =
      T₂.pl.manStart (k + 1)) :
    RunsAgreeUpTo T₁ T₂ k τ := by
  set F := frameOf T b k pn Γ.box.Tera with hFdef
  set ops := recipeOps g Pr κc χ₀ hχ
  set Z₁ := historyOf T T₁ b k pn Γ.box.Tera with hZ₁
  set Z₂ := historyOf T T₂ b k pn Γ.box.Tera with hZ₂
  have hpre := members_agree_aux_prefixAgree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ h₁ h₂
    (by unfold LayerParams.M; rw [show (T₁.pl.P (k + 1)).β = pn.β from h₁.2.1])
    (by unfold LayerParams.M; rw [show (T₂.pl.P (k + 1)).β = pn.β from h₂.2.1])
  rcases eq_or_lt_of_le htk with heq | hlt
  · rw [← heq]; exact hpre
  have htk₁ : T.pl.t k < t₁ := hlt.trans_le hτ₁
  have htk₂ : T.pl.t k < t₂ := hlt.trans_le hτ₂
  have h0k : 0 ≤ T.pl.t k := hΓ₁.tk_nonneg
  obtain ⟨hbase₁, hst₁, hlay₁⟩ := dict₁
  obtain ⟨hbase₂, hst₂, hlay₂⟩ := dict₂
  have hFOK := hΓ₁.frameOK
  obtain ⟨-, hfields, -⟩ :=
    tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK Z₁ Z₂ (rateHist T₁)
        (rateHist T₂) τ hZ hυ
  have hA₁ := h₁.1
  have hA₂ := h₂.1
  have hp₁ := hA₁.pl
  have hp₂ := hA₂.pl
  have hkin₁ := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkin₂ := h₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have htIn0 : ∀ j, j ≤ k + 1 → 0 ≤ T.pl.tIn j := fun j hj ↦ by
    have := (hFOK.tIn_mem j hj).1; rw [hFtIn j hj] at this; exact this
  have htI₁ : ∀ m, m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T₁.pl.t (m - 1) = T.pl.t (m - 1); exact (hp₁.times (m - 1) (by omega)).1
  have htI₂ : ∀ m, m ≤ k + 1 → T₂.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T₂.pl.t (m - 1) = T.pl.t (m - 1); exact (hp₂.times (m - 1) (by omega)).1
  have hxc : ∀ s ∈ Icc 0 τ, T₁.xc s = T₂.xc s := fun s hs ↦ by
    have e := congrArg (fun z : E F ↦ z.2.2.2.1) (hZ s hs); exact e
  have hnode : ∀ j, j ≤ k + 1 → ∀ s ∈ Icc 0 τ, T.pl.tIn j ≤ s → T₁.node j s = T₂.node j s := by
    intro j hj s hs hjs
    have e := congrArg (fun z : E F ↦ z.2.2.2.2.1 ⟨j, by change j < k + 2; omega⟩) (hZ s hs)
    have e' : T₁.node j (max s (T.pl.tIn j)) = T₂.node j (max s (T.pl.tIn j)) := e
    rwa [max_eq_left hjs] at e'
  have hcomp : ∀ (i : Fin (k + 1)), ∀ u ∈ Icc (T.pl.tIn (i.val + 1)) τ,
      Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M) (T₁.pl.X (i.val + 1) u) =
        Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
          (T₂.pl.X (i.val + 1) u) ∧
      T₁.pl.Phi (i.val + 1) u (T.pl.tIn (i.val + 1)) =
        T₂.pl.Phi (i.val + 1) u (T.pl.tIn (i.val + 1)) ∧
      T₁.pl.Rhat (i.val + 1) u (T.pl.tIn (i.val + 1)) =
        T₂.pl.Rhat (i.val + 1) u (T.pl.tIn (i.val + 1)) := by
    intro i u hu
    have e := congrArg (fun z : E F ↦ z.2.2.2.2.2 i) (hZ u ⟨(htIn0 _ (by omega)).trans hu.1, hu.2⟩)
    have e' :
        (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
          (T₁.pl.X (i.val + 1) (max u (T.pl.tIn (i.val + 1)))),
        T₁.pl.Phi (i.val + 1) (max u (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)),
        T₁.pl.Rhat (i.val + 1) (max u (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))) =
      (Analysis.jet ((if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).M)
        (T₂.pl.X (i.val + 1) (max u (T.pl.tIn (i.val + 1)))),
        T₂.pl.Phi (i.val + 1) (max u (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1)),
        T₂.pl.Rhat (i.val + 1) (max u (T.pl.tIn (i.val + 1))) (T.pl.tIn (i.val + 1))) := e
    rw [max_eq_left hu.1] at e'
    exact ⟨congrArg Prod.fst e', congrArg Prod.fst (congrArg Prod.snd e'),
        congrArg Prod.snd (congrArg Prod.snd e')⟩
  have hfieldEq : ∀ m, m ≤ k → ∀ t' ∈ Icc (T.pl.tIn m) τ, T.pl.t k < t' → ∀ x,
      T₁.pl.θL m t' x = T₂.pl.θL m t' x ∧ T₁.pl.omL m t' x = T₂.pl.omL m t' x ∧
      T₁.pl.uL m t' x = T₂.pl.uL m t' x := by
    intro m hm t' ht' _ x
    have ht'0 : t' ∈ Icc 0 τ := ⟨(htIn0 m (by omega)).trans ht'.1, ht'.2⟩
    have ht'₁ : t' ∈ Icc 0 t₁ := ⟨ht'0.1, ht'.2.trans hτ₁⟩
    have ht'₂ : t' ∈ Icc 0 t₂ := ⟨ht'0.1, ht'.2.trans hτ₂⟩
    have hnr : T₁.nodeRel m t' = T₂.nodeRel m t' := by
      unfold Tower.TowerData.nodeRel; rw [hxc t' ht'0, hnode m (by omega) t' ht'0 ht'.1]
    obtain ⟨e1, e2, e3⟩ := hfields m t' ht'0 (by rw [hFtIn m (by omega)]; exact ht'.1)
    have hd : ∀ (TT : Tower.TowerData g κc Pr) (tt : ℝ), t' ∈ Icc 0 tt →
        ((∀ s ∈ Icc 0 tt,
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) 0).Gam s =
            fun x ↦ TT.pl.θL 0 s (x + TT.nodeRel 0 s)) ∧
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) 0).om s =
            fun x ↦ TT.pl.omL 0 s (x + TT.nodeRel 0 s)) ∧
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) 0).v s =
            fun x ↦ TT.pl.uL 0 s (x + TT.nodeRel 0 s))) ∧
        ∀ n, n + 1 ≤ k → (∀ s ∈ Icc (F.tIn (n + 1)) tt,
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) (n + 1)).Gam
            s = fun x ↦ TT.pl.θL (n + 1) s (x + TT.nodeRel (n + 1) s)) ∧
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) (n + 1)).om s =
            fun x ↦ TT.pl.omL (n + 1) s (x + TT.nodeRel (n + 1) s)) ∧
          ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) (n + 1)).v s =
            fun x ↦ TT.pl.uL (n + 1) s (x + TT.nodeRel (n + 1) s)))) →
        ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) m).Gam t' =
          fun x ↦ TT.pl.θL m t' (x + TT.nodeRel m t')) ∧
        ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) m).om t' =
          fun x ↦ TT.pl.omL m t' (x + TT.nodeRel m t')) ∧
        ((fieldOf F Kop Pr κc ops (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) m).v t' = fun x ↦
          TT.pl.uL m t' (x + TT.nodeRel m t')) := by
      intro TT tt htt hh
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; exact hh.1 t' htt
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        exact hh.2 n hm t' ⟨by rw [hFtIn _ (by omega)]; exact ht'.1, htt.2⟩
    obtain ⟨a1, a2, a3⟩ := hd T₁ t₁ ht'₁ ⟨hbase₁, fun n hn ↦ hlay₁ n hn⟩
    obtain ⟨b1, b2, b3⟩ := hd T₂ t₂ ht'₂ ⟨hbase₂, fun n hn ↦ hlay₂ n hn⟩
    have key : ∀ {β : Type} (f₁ f₂ : R2 → β) (c : R2), (fun x ↦ f₁ (x + c)) = (fun x ↦ f₂ (x + c)) →
        ∀ y, f₁ y = f₂ y := by
      intro β f₁ f₂ c h y
      have := congrFun h (y - c); simp only [sub_add_cancel] at this; exact this
    refine ⟨key _ _ (T₁.nodeRel m t') ?_ x, key _ _ (T₁.nodeRel m t') ?_ x,
        key _ _ (T₁.nodeRel m t') ?_ x⟩
    · rw [← a1, e1, b1, hnr]
    · rw [← a2, e2, b2, hnr]
    · rw [← a3, e3, b3, hnr]
  have hreal₁ := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreal₂ := h₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨fun t' ht' ↦ ?_, fun m hm t' ht' x ↦ ?_, fun m hm1 hm t' ht' ↦ ?_, hms⟩,
      hA₁.gamBar.trans hA₂.gamBar.symm, fun t ht ↦ ?_⟩
  · by_cases htk' : t' ≤ T.pl.t k
    · exact hpre.1.1 t' htk'
    · exact congrArg Prod.fst (hZ t' ⟨h0k.trans (le_of_not_ge htk'), ht'⟩)
  · by_cases htk' : t' ≤ T.pl.t k
    · exact hpre.1.2.1 m hm t' ⟨ht'.1, htk'⟩ x
    · rw [htI₁ m (by omega)] at ht'
      exact hfieldEq m (by omega) t' ht' (lt_of_not_ge htk') x
  · obtain ⟨n', rfl⟩ : ∃ n', m = n' + 1 := ⟨m - 1, by omega⟩
    have hn' : n' < k + 1 := by omega
    rw [htI₁ (n' + 1) hm] at ht'
    have ht₁' : t' ∈ Icc (T₁.pl.tIn (n' + 1)) t₁ :=
      ⟨by rw [htI₁ _ hm]; exact ht'.1, ht'.2.trans hτ₁⟩
    have ht₂' : t' ∈ Icc (T₂.pl.tIn (n' + 1)) t₂ :=
      ⟨by rw [htI₂ _ hm]; exact ht'.1, ht'.2.trans hτ₂⟩
    have hMf₁ : (T₁.pl.P (n' + 1)).M = (if n' + 1 ≤ k then T.pl.P (n' + 1) else pn).M := by
      by_cases hle : n' + 1 ≤ k
      · rw [ite_eq_left hle, (hp₁.params _ hle).1]
      · have hk' : n' = k := by omega
        subst hk'
        rw [ite_eq_right hle]
        unfold LayerParams.M
        rw [show (T₁.pl.P (n' + 1)).β = pn.β from h₁.2.1]
    have hMf₂ : (T₂.pl.P (n' + 1)).M = (if n' + 1 ≤ k then T.pl.P (n' + 1) else pn).M := by
      by_cases hle : n' + 1 ≤ k
      · rw [ite_eq_left hle, (hp₂.params _ hle).1]
      · have hk' : n' = k := by omega
        subst hk'
        rw [ite_eq_right hle]
        unfold LayerParams.M
        rw [show (T₂.pl.P (n' + 1)).β = pn.β from h₂.2.1]
    obtain ⟨R₁, hK₁, -⟩ := hreal₁ (n' + 1) hm1 hm
    obtain ⟨R₂, hK₂, -⟩ := hreal₂ (n' + 1) hm1 hm
    have hX : ∀ x, T₁.pl.X (n' + 1) t' x = T₂.pl.X (n' + 1) t' x := by
      intro x
      have e₁ : T₁.pl.X (n' + 1) t' = Analysis.Poly.eval (R₁.Xt t') :=
        funext fun y ↦ (hK₁.X_eq t' ht₁' y).symm
      have e₂ : T₂.pl.X (n' + 1) t' = Analysis.Poly.eval (R₂.Xt t') :=
        funext fun y ↦ (hK₂.X_eq t' ht₂' y).symm
      have j₁ : Analysis.jet (T₁.pl.P (n' + 1)).M (T₁.pl.X (n' + 1) t') = R₁.Xt t' := by
        rw [e₁, Analysis.D3_1_jet_eval]
      have j₂ : Analysis.jet (T₂.pl.P (n' + 1)).M (T₂.pl.X (n' + 1) t') = R₂.Xt t' := by
        rw [e₂, Analysis.D3_1_jet_eval]
      calc T₁.pl.X (n' + 1) t' x = Analysis.Poly.eval (R₁.Xt t') x := congrFun e₁ x
        _ = Analysis.Poly.eval (Analysis.jet (T₁.pl.P (n' + 1)).M (T₁.pl.X (n' + 1) t'))
            x := by rw [j₁]
        _ = Analysis.Poly.eval (Analysis.jet ((if n' + 1 ≤ k then T.pl.P (n' + 1) else pn).M)
            (T₁.pl.X (n' + 1) t')) x :=
            members_agree_aux_evalJet hMf₁ _ _
        _ = Analysis.Poly.eval (Analysis.jet ((if n' + 1 ≤ k then T.pl.P (n' + 1) else pn).M)
            (T₂.pl.X (n' + 1) t')) x := by
            rw [(hcomp ⟨n', hn'⟩ t' ht').1]
        _ = Analysis.Poly.eval (Analysis.jet (T₂.pl.P (n' + 1)).M (T₂.pl.X (n' + 1) t')) x :=
          (members_agree_aux_evalJet hMf₂ _ _).symm
        _ = Analysis.Poly.eval (R₂.Xt t') x := by rw [j₂]
        _ = T₂.pl.X (n' + 1) t' x := (congrFun e₂ x).symm
    refine ⟨hX, fun s hs ↦ ?_⟩
    rw [htI₁ (n' + 1) hm] at hs
    have hs₁ : s ∈ Icc (T₁.pl.tIn (n' + 1)) t₁ := ⟨by rw [htI₁ _ hm]; exact hs.1, hs.2.trans hτ₁⟩
    have hs₂ : s ∈ Icc (T₂.pl.tIn (n' + 1)) t₂ := ⟨by rw [htI₂ _ hm]; exact hs.1, hs.2.trans hτ₂⟩
    obtain ⟨-, hP₁, -, hR₁⟩ := (hkin₁ (n' + 1) hm1 hm).2.2 s hs₁ t' ht₁'
    obtain ⟨-, hP₂, -, hR₂⟩ := (hkin₂ (n' + 1) hm1 hm).2.2 s hs₂ t' ht₂'
    rw [htI₁ _ hm] at hP₁ hR₁
    rw [htI₂ _ hm] at hP₂ hR₂
    exact ⟨by rw [hP₁, hP₂, (hcomp ⟨n', hn'⟩ t' ht').2.1, (hcomp ⟨n', hn'⟩ s hs).2.1],
      by rw [hR₁, hR₂, (hcomp ⟨n', hn'⟩ t' ht').2.2, (hcomp ⟨n', hn'⟩ s hs).2.2]⟩
  · by_cases htk' : t ≤ T.pl.t k
    · exact hpre.2.2 t htk'
    · have ht0 : t ∈ Icc 0 τ := ⟨h0k.trans (le_of_not_ge htk'), ht⟩
      have ht₁' : t ∈ Icc 0 t₁ := ⟨ht0.1, ht0.2.trans hτ₁⟩
      have ht₂' : t ∈ Icc 0 t₂ := ⟨ht0.1, ht0.2.trans hτ₂⟩
      have hxcZ : xcOf F Z₁ t = xcOf F Z₂ t := congrArg (fun z : E F ↦ z.2.2.2.1) (hZ t ht0)
      refine ⟨hxc t ht0, ?_, ?_, fun j hj hjt ↦ hnode j hj t ht0 (by rw [← htI₁ j hj]; exact hjt)⟩
      · funext y
        rw [(hst₁ t ht₁' y).1, (hst₂ t ht₂' y).1]
        unfold vStAt; rw [hυ t ht0, hxcZ]
      · funext y
        rw [(hst₁ t ht₁' y).2, (hst₂ t ht₂' y).2]
        unfold omStAt; rw [hυ t ht0, hxcZ]

/-- `HistOK` up to `t₀` gives `HistOK` up to any earlier time after all entry times. -/
theorem members_agree_aux_histOK {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) {h : ℝ → E F} {υh : ℝ → ℝ} {t₀ t₀' R : ℝ}
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (ht : ∀ n, n ≤ F.k + 1 → F.tIn n ≤ t₀')
    (hle : t₀' ≤ t₀) :
    HistOK F Kop Pr κc ops h υh t₀' R :=
  ⟨ht, hH.Aflat, hH.rate_cont.mono (Icc_subset_Icc_right hle), fun s hs ↦
    hH.rate_bd s ⟨hs.1, hs.2.trans hle⟩⟩

/-- The tower field at time `t` only depends on the rate up to `t`. -/
theorem members_agree_aux_G0_congr {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (φ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (Z : ℝ → E F) (υ υ' : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t)
    (hυ : ∀ s ∈ Icc 0 t, υ s = υ' s) :
    G0 F Kop Pr κc ops φ cw t Z υ = G0 F Kop Pr κc ops φ cw t Z υ' := by
  obtain ⟨hagree, hfields, hgr⟩ :=
    tower_causal F Kop Pr κc ops T R γ c r₀ hF Z Z υ υ' t (fun _ _ ↦ rfl) hυ
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  obtain ⟨hJ, hD⟩ := hgr t htt htIn
  have hUlt : ∀ n, n ≤ F.k + 2 → ∀ x, UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t x =
      UltAt F Z υ' n (fieldsUpTo F Kop Pr κc ops Z υ' n) t x := by
    intro n hn x
    rw [tower_layers_reg_aux_UltAt_eq, tower_layers_reg_aux_UltAt_eq, hυ t htt]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hfields i.val t htt (htIn i.val (by omega))).2.2]
  have hvel : ∀ n, n ≤ F.k + 1 → nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t =
      nodeVelOf F Z υ' n (fieldsUpTo F Kop Pr κc ops Z υ' n) t :=
    fun n hn ↦ hUlt n (by omega) _
  have hUltW : ∀ x, UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t x =
      UltAtW F cw Z υ' (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ' (F.k + 2)) t x := by
    intro x
    rw [tower_layers_reg_aux_UltAtW_eq, tower_layers_reg_aux_UltAtW_eq, hυ t htt]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hfields i.val t htt (htIn i.val (by omega))).2.2]
  have hU : ∀ i : Fin (F.k + 1), (bg F Kop Pr κc ops Z υ (i.val + 1)).U t =
      (bg F Kop Pr κc ops Z υ' (i.val + 1)).U t := fun i ↦
    ((hagree i (htIn _ (by omega))).1.2.2.2 t ⟨htIn _ (by omega), le_rfl⟩).2.1
  have hcoef : ∀ i : Fin (F.k + 1),
      ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ' (i.val + 1)) (kinOf F Z i) t ∧
      ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t =
        ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ' (i.val + 1)) (kinOf F Z i) t := by
    intro i
    have hc := ops.causal (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1))
        (bg F Kop Pr κc ops Z υ' (i.val + 1))
      (kinOf F Z i) (kinOf F Z i) (F.Nof i.val) t (show F.tIn (i.val + 1) =
        F.tIn (i.val + 1) from rfl) (show F.tIn (i.val + 1) ≤ t from htIn (i.val + 1) (by omega))
        (hagree i (htIn _ (by omega)))
    exact ⟨hc.2.2.1, hc.2.2.2⟩
  have hσ : ∀ i : Fin (F.k + 1), (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc =
      (bg F Kop Pr κc ops Z υ' (i.val + 1)).toBackground.sigma κc := by
    intro i
    have hT : (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.Th (F.tIn (i.val + 1)) =
        (bg F Kop Pr κc ops Z υ' (i.val + 1)).toBackground.Th (F.tIn (i.val + 1)) :=
      ((hagree i (htIn _ (by omega))).1.2.2.2 _ ⟨le_rfl, htIn _ (by omega)⟩).1
    simp only [Background.sigma, Background.Aflat, Background.G]
    rw [show (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.tIn = F.tIn (i.val + 1) from rfl,
      show (bg F Kop Pr κc ops Z υ' (i.val + 1)).toBackground.tIn = F.tIn (i.val + 1) from rfl, hT]
  unfold G0
  refine congrArg₂ Prod.mk (by unfold rateMap; rw [hJ, hD])
      (congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by rw [hUltW])
    (congrArg₂ Prod.mk (by rw [hUltW])
      (congrArg₂ Prod.mk (funext fun j ↦ hvel j.val (by omega)) (funext fun i ↦ ?_)))))
  rw [BoussinesqBlowup.Evolution.Tower.local_step_repack_core_aux_truncField _ _ _ _
      t (XtOf F Z i t)
      (hU i), hU i, (hcoef i).1, (hcoef i).2, hσ i]

/-- The tower field only depends on the centre weights of the layers present. -/
theorem members_agree_aux_G0_cw {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (φ : SteeringLaw F) (cw₁ cw₂ : ℕ → ℝ → ℝ) (t : ℝ)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (h : ∀ m, m ≤ F.k + 1 → cw₁ m t = cw₂ m t) :
    G0 F Kop Pr κc ops φ cw₁ t Z υ = G0 F Kop Pr κc ops φ cw₂ t Z υ := by
  have hU : UltAtW F cw₁ Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) =
      UltAtW F cw₂ Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) := by
    rw [tower_layers_reg_aux_UltAtW_eq, tower_layers_reg_aux_UltAtW_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i.val (by omega)]
  unfold G0
  rw [hU]

/-- For an admissible path whose rate follows the steering law, `rateOf` is that rate and `G` is
`G0`. -/
theorem members_agree_aux_rate_eq {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) (φ : SteeringLaw F)
    (hφ : LawReg F φ T R γ c r₀ Lφ Mφ) (cw : ℕ → ℝ → ℝ)
    (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hcompat : υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hυc : ContinuousOn υ (Icc 0 T')) (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s)
    (hυlaw : ∀ t ∈ Icc t₀ T', υ t = rateMap F Kop Pr κc ops φ Z υ t) :
    (∀ s ∈ Icc 0 T', rateOf F Kop Pr κc ops φ t₀ υh Z s = υ s) ∧
    ∀ t ∈ Icc t₀ T', G F Kop Pr κc ops φ cw t₀ υh t Z = G0 F Kop Pr κc ops φ cw t Z υ := by
  obtain ⟨υ₀, -, huniq⟩ := rate_fixedPoint F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h Z υh
      ht₀ hT' hT hh hhR hH hcompat hZ
  obtain ⟨hrc, hrh, hrfix⟩ :=
    rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h Z υh ht₀ hT' hT hh
        hhR hH hcompat hZ
  have h1 := huniq _ hrc hrh hrfix
  have h2 := huniq υ hυc hυh hυlaw
  have heq : ∀ s ∈ Icc 0 T', rateOf F Kop Pr κc ops φ t₀ υh Z s = υ s :=
    fun s hs ↦ (h1 s hs).trans (h2 s hs).symm
  refine ⟨heq, fun t ht ↦ ?_⟩
  change G0 F Kop Pr κc ops φ cw t Z (rateOf F Kop Pr κc ops φ t₀ υh Z) =
      G0 F Kop Pr κc ops φ cw t Z υ
  exact members_agree_aux_G0_congr F Kop Pr κc ops T R γ c r₀ hF φ cw Z _ υ t (ht₀.trans ht.1)
    (fun m hm ↦ (hH.tIn_le m hm).trans ht.1) (fun s hs ↦ heq s ⟨hs.1, hs.2.trans ht.2⟩)

/-- Along an admissible path the rate of a regular steering law is continuous. -/
private theorem members_agree_aux_rateMapCont {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) (φ : SteeringLaw F)
    (hφ : LawReg F φ T R γ c r₀ Lφ Mφ)
    (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ ≤ T') (hT : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z) (hυc : ContinuousOn υ (Icc 0 T'))
    (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s) :
    ContinuousOn (fun t ↦ rateMap F Kop Pr κc ops φ Z υ t) (Icc t₀ T') := by
  obtain ⟨Bυ, hBυ⟩ := (isCompact_Icc : IsCompact (Icc 0 T')).exists_bound_of_continuousOn hυc
  have hυb : ∀ s ∈ Icc 0 T', |υ s| ≤ Bυ := fun s hs ↦ by
    have := hBυ s hs; rwa [Real.norm_eq_abs] at this
  obtain ⟨Rb, -, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Bυ
  obtain ⟨-, -, -, -, hJc, -, hDc, -⟩ := hRb t₀ T' h Z υh υ ht₀ hT' hT hh hhR hH hZ hυc hυh hυb
  have hmap : ContinuousOn (fun t ↦
      ((t, Z t, siteGrads F Kop Pr κc ops Z υ t, nodeGrads F Kop Pr κc ops Z υ t) :
      ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)))) (Icc t₀ T') :=
    continuousOn_id.prodMk ((hZ.cont.mono (Icc_subset_Icc_left ht₀)).prodMk
      ((continuousOn_pi.2 hJc).prodMk (continuousOn_pi.2 hDc)))
  exact hφ.cont.comp hmap fun t ht ↦
      ⟨⟨ht₀.trans ht.1, ht.2.trans hT⟩, hZ.mem t ht, Set.mem_univ _, Set.mem_univ _⟩

/-- Continuous functions that agree on `(a, b)` agree at `a`. -/
private theorem members_agree_aux_eqAtLeft {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (h : ∀ t ∈ Ioo a b, f t = f' t) : f a = f' a := by
  have hmem : Icc a b ∈ 𝓝[>] a := Icc_mem_nhdsGT hab
  have h1 : Filter.Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    (hf a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin hmem
  have h2 : Filter.Tendsto f' (𝓝[>] a) (𝓝 (f' a)) :=
    (hf' a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin hmem
  have hev : f =ᶠ[𝓝[>] a] f' := Filter.mem_of_superset (Ioo_mem_nhdsGT hab) fun t ht ↦ h t ht
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 hev

/-- Two runs that solve the tower system with the same law on a phase interval and agree at its
start have the same history and rate on it, by Volterra uniqueness. -/
theorem members_agree_aux_phase {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ) (Γ : StepConsts k)
    {Λ₁ : ℝ} (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k
      c₁ pn.β Λ₁ pn.aPrev t₁)
    {Λ₂ : ℝ} (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂)
    (hΓ₁ : StepFactsFrame Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    (hΓ₂ : StepFactsFrame Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (φ : SteeringLaw (frameOf T b k pn Γ.box.Tera)) {Lφ Mφ : ℝ}
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) φ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) (a b' : ℝ) (hka : T.pl.t k ≤ a) (hab : a ≤ b')
    (hb₁ : b' ≤ t₁) (hb₂ : b' ≤ t₂)
    (hZa : ∀ s ∈ Icc 0 a, historyOf T T₁ b k pn Γ.box.Tera s = historyOf T T₂ b k pn Γ.box.Tera s)
    (hυa : ∀ s ∈ Icc 0 a, rateHist T₁ s = rateHist T₂ s)
    (hd₁ : ∀ t ∈ Ioo a b', HasDerivAt (historyOf T T₁ b k pn Γ.box.Tera)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ cw t
        (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁)) t)
    (hd₂ : ∀ t ∈ Ioo a b', HasDerivAt (historyOf T T₂ b k pn Γ.box.Tera)
      (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ cw t
        (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂)) t) :
    (∀ s ∈ Icc 0 b', historyOf T T₁ b k pn Γ.box.Tera s = historyOf T T₂ b k pn Γ.box.Tera s) ∧
    (∀ s ∈ Icc 0 b', rateHist T₁ s = rateHist T₂ s) := by
  classical
  rcases eq_or_lt_of_le hab with heq | hab'
  · subst heq; exact ⟨hZa, hυa⟩
  set S := Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀
  set Z₁ := historyOf T T₁ b k pn Γ.box.Tera
  set Z₂ := historyOf T T₂ b k pn Γ.box.Tera
  set υ := rateHist T₁
  have hF := hΓ₁.frameOK
  obtain ⟨L, M, RJ', -, -, -, hfield⟩ :=
    tower_field (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R
        Γ.γ Γ.c Γ.r₀ hF Lφ Mφ
  have hmem₁ : ∀ s ∈ Icc 0 t₁, Z₁ s ∈ S :=
    fun s hs ↦ hΓ₁.mem s hs (mem_closedBall_self hΓ₁.r_pos.le)
  have hmem₂ : ∀ s ∈ Icc 0 t₂, Z₂ s ∈ S :=
    fun s hs ↦ hΓ₂.mem s hs (mem_closedBall_self hΓ₂.r_pos.le)
  have hT₁ : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have h0k : 0 ≤ T.pl.t k := hΓ₁.tk_nonneg
  have h0a : 0 ≤ a := h0k.trans hka
  have hbT : b' ≤ Γ.box.Tera := hb₁.trans hT₁
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have hFtIn_a : ∀ m, m ≤ (frameOf T b k pn Γ.box.Tera).k + 1 →
      (frameOf T b k pn Γ.box.Tera).tIn m ≤ a := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    have := hF.tIn_mono m (k + 1) hm'
    rw [hFtIn (k + 1) le_rfl, show T.pl.tIn (k + 1) = T.pl.t k from by rfl] at this
    exact this.trans hka
  have hH : HistOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) Z₁ υ a Γ.R :=
    members_agree_aux_histOK (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        hΓ₁.histOK hFtIn_a (hab.trans hb₁)
  have hcont₁ : ContinuousOn Z₁ (Icc 0 a) := hΓ₁.cont.mono (Icc_subset_Icc_right (hab.trans hb₁))
  have hhist : ∀ s ∈ Icc 0 a, Z₁ s ∈ S := fun s hs ↦ hmem₁ s ⟨hs.1, hs.2.trans (hab.trans hb₁)⟩
  have adm₁ : ∀ T', T' ≤ t₁ → Kit.VolterraAdm 0 a T' Z₁ S Z₁ := fun T' hT' ↦
    ⟨fun _ _ ↦ rfl, hΓ₁.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hmem₁ s ⟨h0a.trans hs.1, hs.2.trans hT'⟩⟩
  have adm₂ : ∀ T', T' ≤ t₂ → Kit.VolterraAdm 0 a T' Z₁ S Z₂ := fun T' hT' ↦
    ⟨fun s hs ↦ (hZa s hs).symm, hΓ₂.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hmem₂ s ⟨h0a.trans hs.1, hs.2.trans hT'⟩⟩
  have hψs₁ : ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 t₁) := h₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψs₂ : ContDiffOn ℝ ∞ T₂.pl.ψ (Icc 0 t₂) := h₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiff₁ : ∀ s ∈ Ioo 0 t₁, DifferentiableAt ℝ T₁.pl.ψ s := fun s hs ↦
    (hψs₁.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hdiff₂ : ∀ s ∈ Ioo 0 t₂, DifferentiableAt ℝ T₂.pl.ψ s := fun s hs ↦
    (hψs₂.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hdend₁ : DifferentiableAt ℝ T₁.pl.ψ t₁ := h₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hdend₂ : DifferentiableAt ℝ T₂.pl.ψ t₂ := h₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hυc₁ : ContinuousOn υ (Icc 0 t₁) := hΓ₁.histOK.rate_cont
  have hυc₂ : ContinuousOn (rateHist T₂) (Icc 0 t₂) := hΓ₂.histOK.rate_cont
  have hψrow : ∀ {TT : Tower.TowerData g κc Pr} {s : ℝ},
      HasDerivAt (historyOf T TT b k pn Γ.box.Tera)
        (G0 (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ cw s
          (historyOf T TT b k pn Γ.box.Tera) (rateHist TT)) s →
      rateHist TT s = rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
        (historyOf T TT b k pn Γ.box.Tera) (rateHist TT) s := by
    intro TT s h
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt s h).deriv
    change deriv TT.pl.ψ s = _
    exact h2
  have hrc₁ : ContinuousOn (fun t ↦
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ Z₁ υ t)
      (Icc a b') :=
    members_agree_aux_rateMapCont (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ hφ a b' Z₁ Z₁ υ υ h0a hab hbT hcont₁ hhist hH
      (adm₁ b' hb₁) (hυc₁.mono (Icc_subset_Icc_right hb₁)) (fun _ _ ↦ rfl)
  have hcompat₁ : υ a = rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) φ Z₁ υ a :=
    members_agree_aux_eqAtLeft hab' (hυc₁.mono (Icc_subset_Icc (h0a) hb₁)) hrc₁
      (fun t ht ↦ hψrow (hd₁ t ht))
  have hcompat₂ : υ a = rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ
      Z₂ (rateHist T₂) a := by
    have hrc₂ : ContinuousOn (fun t ↦
        rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        φ Z₂ (rateHist T₂) t) (Icc a b') :=
      members_agree_aux_rateMapCont (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ hφ a b' Z₁ Z₂ υ
        (rateHist T₂) h0a hab hbT
        hcont₁ hhist hH (adm₂ b' hb₂) (hυc₂.mono (Icc_subset_Icc_right hb₂))
          (fun s hs ↦ (hυa s hs).symm)
    have h2 := members_agree_aux_eqAtLeft hab' (hυc₂.mono (Icc_subset_Icc h0a hb₂)) hrc₂
        (fun t ht ↦ hψrow (hd₂ t ht))
    rw [← hυa a ⟨h0a, le_rfl⟩] at h2
    exact h2
  have hV : Kit.IsVolterraField
      (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) φ cw a υ) 0
      a b' Z₁ S L M :=
    (hfield φ hφ cw hcw a b' Z₁ υ h0a hab hbT hcont₁ hhist hH hcompat₁).1
  have hsol₁ : ∀ t ∈ Ioo a b',
      HasDerivAt Z₁ (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) φ cw a υ t Z₁) t := by
    intro t ht
    obtain ⟨-, hG⟩ := members_agree_aux_rate_eq (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ hφ cw a t Z₁ Z₁ υ υ
      h0a ht.1.le (ht.2.le.trans hbT) hcont₁ hhist hH hcompat₁ (adm₁ t (ht.2.le.trans hb₁))
        (hυc₁.mono (Icc_subset_Icc_right (ht.2.le.trans hb₁)))
      (fun _ _ ↦ rfl)
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · rw [← h0]; exact hcompat₁
        · exact hψrow (hd₁ s ⟨h0, hs.2.trans_lt ht.2⟩))
    rw [hG t ⟨ht.1.le, le_rfl⟩]; exact hd₁ t ht
  have hsol₂ : ∀ t ∈ Ioo a b',
      HasDerivAt Z₂ (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) φ cw a υ t Z₂) t := by
    intro t ht
    obtain ⟨-, hG⟩ := members_agree_aux_rate_eq (frameOf T b k pn Γ.box.Tera) Kop Pr κc
        (recipeOps g Pr κc χ₀ hχ) hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ hφ cw a t Z₁ Z₂
        υ (rateHist T₂)
      h0a ht.1.le (ht.2.le.trans hbT) hcont₁ hhist hH hcompat₁ (adm₂ t (ht.2.le.trans hb₂))
        (hυc₂.mono (Icc_subset_Icc_right (ht.2.le.trans hb₂)))
      (fun s hs ↦ (hυa s hs).symm)
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · rw [← h0, ← hυa a ⟨h0a, le_rfl⟩]; exact hcompat₂
        · exact hψrow (hd₂ s ⟨h0, hs.2.trans_lt ht.2⟩))
    rw [hG t ⟨ht.1.le, le_rfl⟩]; exact hd₂ t ht
  have hZb : ∀ s ∈ Icc 0 b', Z₁ s = Z₂ s :=
    BoussinesqBlowup.Evolution.Tower.volterra_unique_of_Ioo h0a hV.lipschitz (adm₁ b' hb₁)
      (adm₂ b' hb₂) hsol₁ hsol₂
  refine ⟨hZb, fun s hs ↦ ?_⟩
  have hψeq : ∀ r ∈ Icc 0 b', T₁.pl.ψ r = T₂.pl.ψ r := fun r hr ↦ congrArg Prod.fst (hZb r hr)
  by_cases hsa : s ≤ a
  · exact hυa s ⟨hs.1, hsa⟩
  have has : a < s := lt_of_not_ge hsa
  have h0s : 0 < s := h0a.trans_lt has
  change deriv T₁.pl.ψ s = deriv T₂.pl.ψ s
  rcases lt_or_eq_of_le hs.2 with hlt | _
  · exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Ioo_mem_nhds h0s hlt) fun r hr ↦
        hψeq r ⟨hr.1.le, hr.2.le⟩)
  · have hd₁' : DifferentiableAt ℝ T₁.pl.ψ s := by
      rcases lt_or_eq_of_le (hs.2.trans hb₁) with hl | he
      · exact hdiff₁ s ⟨h0s, hl⟩
      · rw [he]; exact hdend₁
    have hd₂' : DifferentiableAt ℝ T₂.pl.ψ s := by
      rcases lt_or_eq_of_le (hs.2.trans hb₂) with hl | he
      · exact hdiff₂ s ⟨h0s, hl⟩
      · rw [he]; exact hdend₂
    have h1 : HasDerivWithinAt T₂.pl.ψ (deriv T₁.pl.ψ s) (Icc 0 s) s :=
      hd₁'.hasDerivAt.hasDerivWithinAt.congr (fun r hr ↦ (hψeq r ⟨hr.1, hr.2.trans hs.2⟩).symm)
        (hψeq s hs).symm
    have hU : UniqueDiffWithinAt ℝ (Icc 0 s) s := uniqueDiffOn_Icc h0s s ⟨h0s.le, le_rfl⟩
    rw [← hd₂'.hasDerivAt.hasDerivWithinAt.derivWithin hU, h1.derivWithin hU]

/-- Runs with the same history at `t` have the same gradient amplitude `Agrad` of layer `k`. -/
private theorem members_agree_aux_Agrad {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T T₁ T₂ : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (Tera t : ℝ) (hA₁ : T.pl.AgreesUpTo T₁.pl k) (hA₂ : T.pl.AgreesUpTo T₂.pl k)
    (ht : T.pl.t k ≤ t) (hmono : T.pl.tIn k ≤ T.pl.t k)
    (hZ : historyOf T T₁ b k pn Tera t = historyOf T T₂ b k pn Tera t) :
      T₁.pl.Agrad k t = T₂.pl.Agrad k t := by
  obtain ⟨-, hp₁, -, -⟩ := historyOf_reads T T₁ b k pn Tera t
    (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht) (hmono.trans ht)
  obtain ⟨-, hp₂, -, -⟩ := historyOf_reads T T₂ b k pn Tera t
    (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht) (hmono.trans ht)
  have hxiN : T₁.pl.xiN k t = T₂.pl.xiN k t := by rw [← hp₁, ← hp₂, hZ]
  have hbase : T₁.pl.base = T₂.pl.base := by rw [hA₁.base, hA₂.base]
  have hP : ∀ m, m ≤ k → T₁.pl.P m = T₂.pl.P m := fun m hm ↦ by
    rw [(hA₁.params m hm).1, (hA₂.params m hm).1]
  have hN : ∀ m, m ≤ k → T₁.pl.N m = T₂.pl.N m := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [hbase]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hP m hm]
  have hxi : T₁.pl.xi k t = T₂.pl.xi k t := by unfold Tower.TowerData.xi; rw [hN k le_rfl, hxiN]
  unfold Tower.TowerData.Agrad
  rw [hxi]
  congr 2
  unfold Tower.TowerData.Theta
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [hbase]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have htIn₁ : T₁.pl.tIn (k' + 1) = T.pl.tIn (k' + 1) := by
      change T₁.pl.t (k' + 1 - 1) = T.pl.t (k' + 1 - 1); exact (hA₁.times _ (by omega)).1
    have htIn₂ : T₂.pl.tIn (k' + 1) = T.pl.tIn (k' + 1) := by
      change T₂.pl.t (k' + 1 - 1) = T.pl.t (k' + 1 - 1); exact (hA₂.times _ (by omega)).1
    have hmax : max t (T.pl.tIn (k' + 1)) = t := max_eq_left (hmono.trans ht)
    have hg : T₁.pl.growth (k' + 1) t = T₂.pl.growth (k' + 1) t := by
      unfold Tower.TowerData.growth
      have e := congrArg (fun z : E (frameOf T b (k' + 1) pn Tera) ↦
          (z.2.2.2.2.2 ⟨k', by change k' < k' + 1 + 1; omega⟩).2.2) hZ
      have e' : T₁.pl.Rhat (k' + 1) (max t (T.pl.tIn (k' + 1))) (T.pl.tIn (k' + 1)) =
          T₂.pl.Rhat (k' + 1) (max t (T.pl.tIn (k' + 1))) (T.pl.tIn (k' + 1)) := e
      rw [hmax] at e'
      rw [htIn₁, htIn₂, e']
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Tower.TowerData.ramp
    rw [Nat.add_sub_cancel, hN k' (by omega), htIn₁, htIn₂, hP (k' + 1) le_rfl, hg]

/-- Core of `members_agree_preCrossing`: two members agree as runs up to any time before the
crossing, and they cross at the same slow time with the same slope. -/
private theorem members_agree_preCrossing_core {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ Λ₁ Λ₂ : ℝ)
    (Γ : StepConsts k)
    (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k
      c₁ pn.β Λ₁ pn.aPrev t₁) (hB₁ : T₁.BaseOKRing Cg b)
    (hΓ₁ : StepFactsFrame Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    (pre₁ : SolvesStagePre Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    (dict₁ : (∀ s ∈ Icc 0 t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).Gam s =
            fun x ↦ T₁.pl.θL 0 s (x + T₁.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).om s =
            fun x ↦ T₁.pl.omL 0 s (x + T₁.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) 0).v s =
            fun x ↦ T₁.pl.uL 0 s (x + T₁.nodeRel 0 s))) ∧
      (∀ s ∈ Icc 0 t₁, ∀ y, T₁.vSt s y =
        vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) s y ∧
        T₁.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₁ b k pn Γ.box.Tera)
          (rateHist T₁) s y) ∧
      (∀ n, n + 1 ≤ k → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₁,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).Gam s =
            fun x ↦ T₁.pl.θL (n + 1) s (x + T₁.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).om s =
            fun x ↦ T₁.pl.omL (n + 1) s (x + T₁.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (n + 1)).v s =
            fun x ↦ T₁.pl.uL (n + 1) s (x + T₁.nodeRel (n + 1) s))))
    (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂) (hB₂ : T₂.BaseOKRing Cg b)
    (hΓ₂ : StepFactsFrame Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (pre₂ : SolvesStagePre Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (dict₂ : (∀ s ∈ Icc 0 t₂,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).Gam s =
            fun x ↦ T₂.pl.θL 0 s (x + T₂.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).om s =
            fun x ↦ T₂.pl.omL 0 s (x + T₂.nodeRel 0 s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) 0).v s =
            fun x ↦ T₂.pl.uL 0 s (x + T₂.nodeRel 0 s))) ∧
      (∀ s ∈ Icc 0 t₂, ∀ y, T₂.vSt s y =
        vStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) s y ∧
        T₂.omSt s y = omStAt (frameOf T b k pn Γ.box.Tera) (historyOf T T₂ b k pn Γ.box.Tera)
          (rateHist T₂) s y) ∧
      (∀ n, n + 1 ≤ k → ∀ s ∈ Icc ((frameOf T b k pn Γ.box.Tera).tIn (n + 1)) t₂,
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).Gam s =
            fun x ↦ T₂.pl.θL (n + 1) s (x + T₂.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).om s =
            fun x ↦ T₂.pl.omL (n + 1) s (x + T₂.nodeRel (n + 1) s)) ∧
        ((fieldOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (n + 1)).v s =
            fun x ↦ T₂.pl.uL (n + 1) s (x + T₂.nodeRel (n + 1) s))))
    (hcwt : ∀ m, m ≤ k → ∀ t ∈ Icc 0 (min t₁ t₂), Tower.TowerData.cwt T₁ m t =
      Tower.TowerData.cwt T₂ m t) :
    (∀ τ : ℝ, τ ≤ min t₁ t₂ → (∀ sv : ℝ, Crossed T₁ k sv → τ ≤ T₁.pl.ofSlow k sv) →
      RunsAgreeUpTo T₁ T₂ k τ) ∧
    (∀ sv σv : ℝ, T₁.pl.manStart (k + 1) ≤ min t₁ t₂ → Crossed T₁ k sv → CrossSlope T₁ k sv σv →
      T₁.pl.ofSlow k sv ≤ min t₁ t₂ →
      Crossed T₂ k sv ∧ CrossSlope T₂ k sv σv ∧ T₂.pl.ofSlow k sv = T₁.pl.ofSlow k sv ∧
      T₂.pl.varpiS k = T₁.pl.varpiS k ∧
        T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) ∧ T₂.pl.manStart (k + 1) =
          T₁.pl.manStart (k + 1)) := by
  classical
  have hFOK := hΓ₁.frameOK
  have hBOK := hΓ₁.boxOK
  set F := frameOf T b k pn Γ.box.Tera with hFdef
  set ops := recipeOps g Pr κc χ₀ hχ
  set Z₁ := historyOf T T₁ b k pn Γ.box.Tera with hZ₁def
  set Z₂ := historyOf T T₂ b k pn Γ.box.Tera with hZ₂def
  have hRJ0 : 0 ≤ Γ.RJ := by
    have h := (hΓ₁.gradJ (T.pl.t k) ⟨le_rfl, h₁.2.2.2.1⟩ ⟨0, by omega⟩).1
    linarith [(norm_nonneg _).trans h, hΓ₁.ρ_pos]
  obtain ⟨Lw, Mw, -, -, hregW⟩ :=
    lawW_reg F Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg hFOK.c_pos hRJ0
  obtain ⟨LO, MO, -, -, hregO⟩ :=
    lawO_reg F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hFOK.R_nonneg hFOK.c_pos hRJ0
  obtain ⟨-, -, win₁, open₁⟩ := pre₁
  obtain ⟨-, -, win₂, open₂⟩ := pre₂
  have h₁' := h₁
  have h₂' := h₂
  obtain ⟨hA₁, -, -, htk₁, htm₁, -, -, -, -, hlt7₁, heq8₁, -, _, hends₁, -, hman₁, -⟩ := h₁'
  obtain ⟨hA₂, -, -, htk₂, htm₂, -, -, -, -, hlt7₂, heq8₂, -, _, hends₂, -, hman₂, -⟩ := h₂'
  have hp₁ := hA₁.pl
  have hp₂ := hA₂.pl
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have := hFOK.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have hmk : T.pl.tIn k ≤ T.pl.t k := htInk k (by omega)
  have h0k : 0 ≤ T.pl.t k := hΓ₁.tk_nonneg
  have hpre := members_agree_aux_prefix Kop hK χ₀ hχ ηc T T₁ T₂ b k pn Γ.box.Tera c₁ c₂ t₁ t₂ h₁ h₂
    (by unfold LayerParams.M; rw [show (T₁.pl.P (k + 1)).β = pn.β from h₁.2.1])
    (by unfold LayerParams.M; rw [show (T₂.pl.P (k + 1)).β = pn.β from h₂.2.1]) htInk
  have hpreυ : ∀ s ∈ Icc 0 (T.pl.t k), rateHist T₁ s = rateHist T₂ s := by
    intro s hs
    change deriv T₁.pl.ψ s = deriv T₂.pl.ψ s
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Iio_mem_nhds hlt) fun r hr ↦ by
        change T₁.pl.ψ r = T₂.pl.ψ r; rw [hp₁.control r (le_of_lt hr), hp₂.control r (le_of_lt hr)])
    · rw [heq, hp₁.control_deriv, hp₂.control_deriv]
  have hψ0 : T₁.pl.psi0 (k + 1) = T₂.pl.psi0 (k + 1) := by
    change (T₁.pl.P (k + 1)).psi0 = (T₂.pl.P (k + 1)).psi0
    unfold LayerParams.psi0
    rw [show (T₁.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) from h₁.2.2.1,
        show (T₂.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) from h₂.2.2.1,
      show (T₁.pl.P (k + 1)).aPrev = pn.aPrev from h₁.2.2.2.2.2.2.2.1,
        show (T₂.pl.P (k + 1)).aPrev = pn.aPrev from h₂.2.2.2.2.2.2.2.1]
  have hψ₁ : 0 < T₁.pl.psi0 (k + 1) := hBOK.psi.trans_le hΓ₁.psi_box.1
  have hψ₂ : 0 < T₂.pl.psi0 (k + 1) := hBOK.psi.trans_le hΓ₂.psi_box.1
  have hϖ₁ : T₁.pl.manStart (k + 1) ≤ t₁ → 0 < T₁.pl.varpiS k :=
    fun h ↦ hBOK.varpi.trans_le (hΓ₁.varpi h).1
  have hϖ₂ : T₂.pl.manStart (k + 1) ≤ t₂ → 0 < T₂.pl.varpiS k :=
    fun h ↦ hBOK.varpi.trans_le (hΓ₂.varpi h).1
  have hϖ0₁ : 0 ≤ T₁.pl.varpiS k := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    exact mul_nonneg (mul_nonneg hΓ₁.steer_pos.le
        (Real.rpow_nonneg (T₁.pl.P (k + 1)).aPrev_pos.le _)) (Real.sqrt_nonneg _)
  have hϖ0₂ : 0 ≤ T₂.pl.varpiS k := by
    unfold Tower.TowerData.varpiS Tower.TowerData.psi0 LayerParams.psi0
    exact mul_nonneg (mul_nonneg hΓ₂.steer_pos.le
        (Real.rpow_nonneg (T₂.pl.P (k + 1)).aPrev_pos.le _)) (Real.sqrt_nonneg _)
  have hm₁0 : 0 ≤ T₁.pl.manStart (k + 1) := h0k.trans htm₁.le
  have hm₂0 : 0 ≤ T₂.pl.manStart (k + 1) := h0k.trans htm₂.le
  have hC₁ : ∀ t, T.pl.t k ≤ t → T₁.pl.childC k t = Cof F (T₁.pl.psi0 (k + 1)) (Z₁ t) := fun t ht ↦
    ((historyOf_reads T T₁ b k pn Γ.box.Tera t
      (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht)
      (hmk.trans ht)).2.2.2).symm
  have hC₂ : ∀ t, T.pl.t k ≤ t → T₂.pl.childC k t = Cof F (T₁.pl.psi0 (k + 1)) (Z₂ t) :=
    fun t ht ↦ by
    rw [hψ0]
    exact ((historyOf_reads T T₂ b k pn Γ.box.Tera t
        (by change T.pl.t (k + 1 - 1) ≤ t; rw [Nat.add_sub_cancel]; exact ht)
        (hmk.trans ht)).2.2.2).symm
  have hslow₁ : ∀ t', T₁.pl.slow k t' = T₁.pl.varpiS k * (t' - T₁.pl.manStart (k + 1)) :=
    fun _ ↦ rfl
  have hslow₂ : ∀ t', T₂.pl.slow k t' = T₂.pl.varpiS k * (t' - T₂.pl.manStart (k + 1)) :=
    fun _ ↦ rfl
  have slowfacts : ∀ (U : BoussinesqBlowup.Tower.TowerData κc Pr), 0 < U.varpiS k →
      (∀ s, U.slow k (U.ofSlow k s) = s) ∧ StrictMono (U.ofSlow k) ∧
      (∀ s, 0 ≤ s → U.manStart (k + 1) ≤ U.ofSlow k s) := by
    intro U hϖ
    refine ⟨fun s ↦ ?_, fun a b hab ↦ ?_, fun s hs ↦ ?_⟩
    · change U.varpiS k * (U.ofSlow k s - U.manStart (k + 1)) = s
      unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
    · unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right hab hϖ]
    · unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hs hϖ.le)
  have HIT : ∀ u, u ≤ t₁ → u ≤ t₂ → (∀ s ∈ Icc 0 u, Z₁ s = Z₂ s) →
      (T₁.pl.manStart (k + 1) ≤ u ∨ T₂.pl.manStart (k + 1) ≤ u) → T₁.pl.manStart (k + 1) =
        T₂.pl.manStart (k + 1) := by
    intro u hu₁ hu₂ hZu hor
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [hB₁.manStart1, hB₂.manStart1, hp₁.base, hp₂.base]
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm₁u : T₁.pl.manStart (k + 1) ≤ u := hor.elim id (fun h ↦ hlt.le.trans h)
        have e1 := heq8₁ (hm₁u.trans hu₁)
        have e2 := hlt7₂ hk _ ⟨htm₁.le, hm₁u.trans hu₂⟩ hlt
        rw [hC₁ _ htm₁.le] at e1
        rw [hC₂ _ htm₁.le, ← hZu _ ⟨hm₁0, hm₁u⟩, e1, ← hψ0] at e2
        exact lt_irrefl _ e2
      · have hm₂u : T₂.pl.manStart (k + 1) ≤ u := hor.elim (fun h ↦ hgt.le.trans h) id
        have e1 := heq8₂ (hm₂u.trans hu₂)
        have e2 := hlt7₁ hk _ ⟨htm₂.le, hm₂u.trans hu₁⟩ hgt
        rw [hC₂ _ htm₂.le, ← hZu _ ⟨hm₂0, hm₂u⟩, ← hψ0] at e1
        rw [hC₁ _ htm₂.le, e1] at e2
        exact lt_irrefl _ e2
  have hβ : ∀ s, 0 ≤ s → 0 < T₁.pl.varpiS k → 0 < T₂.pl.varpiS k → T₁.pl.manStart (k + 1) =
      T₂.pl.manStart (k + 1) →
      T₁.pl.varpiS k = T₂.pl.varpiS k → Z₁ (T₁.pl.ofSlow k s) = Z₂ (T₁.pl.ofSlow k s) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl s) (T₁.pl.childC k (T₁.pl.ofSlow k s)) =
        overTilt (T₂.pl.psi0 (k + 1)) (flatControl s) (T₂.pl.childC k (T₂.pl.ofSlow k s)) := by
    intro s hs hϖa hϖb hms hϖ hZs
    obtain ⟨-, -, hof0₁⟩ := slowfacts T₁.pl hϖa
    obtain ⟨-, -, hof0₂⟩ := slowfacts T₂.pl hϖb
    have hofs : T₁.pl.ofSlow k s = T₂.pl.ofSlow k s := by
      unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    rw [hC₁ _ (htm₁.le.trans (hof0₁ s hs)), hC₂ _ (htm₂.le.trans (hof0₂ s hs)), ← hofs, hZs, hψ0]
  have CORE : ∀ τ, T.pl.t k ≤ τ → τ ≤ t₁ → τ ≤ t₂ →
      (∀ sv : ℝ, Crossed T₁ k sv → τ ≤ T₁.pl.ofSlow k sv) →
      (∀ s ∈ Icc 0 τ, Z₁ s = Z₂ s) ∧ (∀ s ∈ Icc 0 τ, rateHist T₁ s = rateHist T₂ s) := by
    intro τ _ hτ₁ hτ₂ hcr
    set w : ℝ := min τ (min (T₁.pl.manStart (k + 1)) (T₂.pl.manStart (k + 1)))
    have hwτ : w ≤ τ := min_le_left _ _
    have hwm₁ : w ≤ T₁.pl.manStart (k + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hwm₂ : w ≤ T₂.pl.manStart (k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hw : (∀ s ∈ Icc 0 w, Z₁ s = Z₂ s) ∧ (∀ s ∈ Icc 0 w, rateHist T₁ s = rateHist T₂ s) := by
      rcases le_or_gt w (T.pl.t k) with hwk | hwk
      · exact ⟨fun s hs ↦ hpre s ⟨hs.1, hs.2.trans hwk⟩, fun s hs ↦ hpreυ s ⟨hs.1, hs.2.trans hwk⟩⟩
      · exact members_agree_aux_phase Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ Γ h₁ h₂ hΓ₁ hΓ₂
            (lawW F Γ.RJ) hregW (Tower.TowerData.cwt T₁) (cwt_centreWeightOK T₁) (T.pl.t k) w
          le_rfl hwk.le (hwτ.trans hτ₁) (hwτ.trans hτ₂) hpre hpreυ
          (fun t ht ↦ win₁ t ⟨ht.1, lt_min (ht.2.trans_le (hwτ.trans hτ₁)) (ht.2.trans_le hwm₁)⟩)
          (fun t ht ↦
            (win₂ t ⟨ht.1, lt_min (ht.2.trans_le (hwτ.trans hτ₂)) (ht.2.trans_le hwm₂)⟩).congr_deriv
            (members_agree_aux_G0_cw F Kop Pr κc ops _ (Tower.TowerData.cwt T₂)
              (Tower.TowerData.cwt T₁)
              t _ _ fun m hm ↦ by
              rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
              · exact (hcwt m (by omega) t ⟨h0k.trans ht.1.le,
                    (ht.2.le.trans hwτ).trans (le_min hτ₁ hτ₂)⟩).symm
              · have hm : m = k + 1 := by have hFk : F.k = k := rfl; omega
                subst hm
                change (if k + 1 = 0 then (1 : ℝ) else T₂.chiK (k + 1 - 1) t) =
                    (if k + 1 = 0 then (1 : ℝ) else T₁.chiK (k + 1 - 1) t)
                rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
                    Nat.add_sub_cancel,
                  T₂.chiK_eq_zero_of_le_manStart k t hϖ0₂ (ht.2.le.trans hwm₂),
                    T₁.chiK_eq_zero_of_le_manStart k t hϖ0₁ (ht.2.le.trans hwm₁)]))
    by_cases hτm : τ ≤ min (T₁.pl.manStart (k + 1)) (T₂.pl.manStart (k + 1))
    · rw [show w = τ from min_eq_left hτm] at hw; exact hw
    have hτm' : min (T₁.pl.manStart (k + 1)) (T₂.pl.manStart (k + 1)) < τ := lt_of_not_ge hτm
    have hwm : w = min (T₁.pl.manStart (k + 1)) (T₂.pl.manStart (k + 1)) := min_eq_right hτm'.le
    have hms : T₁.pl.manStart (k + 1) = T₂.pl.manStart (k + 1) := by
      refine HIT w (hwτ.trans hτ₁) (hwτ.trans hτ₂) hw.1 ?_
      rcases le_total (T₁.pl.manStart (k + 1)) (T₂.pl.manStart (k + 1)) with h | h
      · left; rw [hwm, min_eq_left h]
      · right; rw [hwm, min_eq_right h]
    have hw₁ : w = T₁.pl.manStart (k + 1) := by rw [hwm, ← hms, min_self]
    have hm₁τ : T₁.pl.manStart (k + 1) ≤ τ := hw₁ ▸ hwτ
    have hm₂τ : T₂.pl.manStart (k + 1) ≤ τ := hms ▸ hm₁τ
    have hϖ₁' := hϖ₁ (hm₁τ.trans hτ₁)
    have hϖ₂' := hϖ₂ (hm₂τ.trans hτ₂)
    obtain ⟨hofs₁, hofmono₁, hof0₁⟩ := slowfacts T₁.pl hϖ₁'
    obtain ⟨hofs₂, hofmono₂, hof0₂⟩ := slowfacts T₂.pl hϖ₂'
    obtain ⟨ψr₁, pe₁, C₁, SD₁, -, -, hexc₁, hCψ₁⟩ := hman₁ (hm₁τ.trans hτ₁)
    obtain ⟨ψr₂, pe₂, C₂, SD₂, -, -, hexc₂, hCψ₂⟩ := hman₂ (hm₂τ.trans hτ₂)
    obtain ⟨sv₁, σ₁, hpos₁, hlt₁, heq₁, -, -, -⟩ := hexc₁
    obtain ⟨sv₂, σ₂, hpos₂, hlt₂, heq₂, -, -, -⟩ := hexc₂
    have hAg : T₁.pl.Agrad k (T₁.pl.manStart (k + 1)) = T₂.pl.Agrad k (T₂.pl.manStart (k + 1)) := by
      rw [← hms]
      exact members_agree_aux_Agrad T T₁ T₂ b k pn Γ.box.Tera _ hp₁ hp₂ htm₁.le hmk (hw.1 _
        ⟨hm₁0, hw₁ ▸ le_rfl⟩)
    have hϖ : T₁.pl.varpiS k = T₂.pl.varpiS k := by unfold Tower.TowerData.varpiS; rw [hψ0, hAg]
    have hofs : ∀ s, T₁.pl.ofSlow k s = T₂.pl.ofSlow k s := fun s ↦ by
      unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    have hCC₁ : ∀ s, 0 ≤ s → T₁.pl.ofSlow k s ≤ t₁ → C₁ s = T₁.pl.childC k (T₁.pl.ofSlow k s) :=
      fun s hs hst ↦ by
      have := (hCψ₁ _ ⟨hof0₁ s hs, hst⟩).1; rwa [hofs₁] at this
    have hCC₂ : ∀ s, 0 ≤ s → T₂.pl.ofSlow k s ≤ t₂ → C₂ s = T₂.pl.childC k (T₂.pl.ofSlow k s) :=
      fun s hs hst ↦ by
      have := (hCψ₂ _ ⟨hof0₂ s hs, hst⟩).1; rwa [hofs₂] at this
    have hsv₁ : T₁.pl.slow k τ ≤ sv₁ := by
      by_contra hcon
      have hcon' : sv₁ < T₁.pl.slow k τ := lt_of_not_ge hcon
      have hofτ : T₁.pl.ofSlow k sv₁ < τ := by
        have := hofmono₁ hcon'
        rwa [show T₁.pl.ofSlow k (T₁.pl.slow k τ) = τ from by
          rw [hslow₁]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₁'.ne']; ring] at this
      have hX : Crossed T₁ k sv₁ := by
        refine ⟨hpos₁, fun s hs ↦ ?_, ?_⟩
        · rw [← hCC₁ s hs.1 (((hofmono₁ hs.2).trans hofτ).le.trans hτ₁)]; exact hlt₁ s hs
        · rw [← hCC₁ sv₁ hpos₁.le (hofτ.le.trans hτ₁)]; exact heq₁
      exact absurd (hcr sv₁ hX) (not_le.2 hofτ)
    set e : ℝ := min τ (T₂.pl.ofSlow k sv₂)
    have heτ : e ≤ τ := min_le_left _ _
    have hm₁e : T₁.pl.manStart (k + 1) ≤ e := le_min hm₁τ (by rw [hms]; exact hof0₂ _ hpos₂.le)
    have hm₂e : T₂.pl.manStart (k + 1) ≤ e := hms ▸ hm₁e
    have hnc₁ : ∀ s ∈ Ico 0 (T₁.pl.slow k e),
        overTilt (T₁.pl.psi0 (k + 1)) (flatControl s) (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1 := by
      intro s hs
      have hse : s < T₁.pl.slow k τ := hs.2.trans_le (by cas)
      have hs1 : s < sv₁ := hse.trans_le hsv₁
      have hofst : T₁.pl.ofSlow k s ≤ t₁ := by
        have := hofmono₁ hse
        rw [show T₁.pl.ofSlow k (T₁.pl.slow k τ) = τ from by
          rw [hslow₁]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₁'.ne']; ring] at this
        exact this.le.trans hτ₁
      rw [← hCC₁ s hs.1 hofst]; exact hlt₁ s ⟨hs.1, hs1⟩
    have hnc₂ : ∀ s ∈ Ico 0 (T₂.pl.slow k e),
        overTilt (T₂.pl.psi0 (k + 1)) (flatControl s) (T₂.pl.childC k (T₂.pl.ofSlow k s)) < 1 := by
      intro s hs
      have hse : s < sv₂ := hs.2.trans_le (by
        rw [← hofs₂ sv₂, hslow₂, hslow₂]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) _) hϖ₂'.le)
      have hoe : T₂.pl.ofSlow k (T₂.pl.slow k e) = e := by
        rw [hslow₂]; unfold Tower.TowerData.ofSlow; field_simp [hϖ₂'.ne']; ring
      have hofst : T₂.pl.ofSlow k s ≤ t₂ := by
        have h1 := hofmono₂ hs.2
        rw [hoe] at h1
        exact h1.le.trans (heτ.trans hτ₂)
      rw [← hCC₂ s hs.1 hofst]; exact hlt₂ s ⟨hs.1, hse⟩
    set pd₁ : PhaseData := phaseDataOf T₁ k 0 Γ.box.sigLo c₁.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor
    have hlaw : lawO F (phaseDataOf T₂ k 0 Γ.box.sigLo c₂.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor)
        Γ.RJ = lawO F pd₁ Γ.RJ := by
      funext t z J D
      change (aW F Γ.RJ z D + T₂.pl.varpiS k * T₂.pl.psi0 (k + 1) *
          deriv flatStep (T₂.pl.varpiS k * (t - T₂.pl.manStart (k + 1)))) / denClamp (sigW F z) =
        (aW F Γ.RJ z D + T₁.pl.varpiS k * T₁.pl.psi0 (k + 1) *
          deriv flatStep (T₁.pl.varpiS k * (t - T₁.pl.manStart (k + 1)))) / denClamp (sigW F z)
      rw [hψ0, hϖ, hms]
    have ht₁era : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
    have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
      (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
    have hin₁ : pd₁.InBox Γ.box := by
      refine ⟨hΓ₁.psi_box, hΓ₁.varpi (hm₁τ.trans hτ₁), ⟨hm₁0, hm₁τ.trans (hτ₁.trans ht₁era)⟩, ?_,
          ⟨le_rfl, hBOK.sig⟩, hΓ₁.D, rfl, rfl, rfl⟩
      change T₁.pl.ofSlow k 0 ∈ Icc 0 Γ.box.TcrossHi
      unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
      exact ⟨hm₁0, (hm₁τ.trans (hτ₁.trans ht₁era)).trans hTx⟩
    have hregO₁ := hregO pd₁ hin₁
    have he : (∀ s ∈ Icc 0 e, Z₁ s = Z₂ s) ∧ (∀ s ∈ Icc 0 e, rateHist T₁ s = rateHist T₂ s) :=
      members_agree_aux_phase Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ Γ h₁ h₂ hΓ₁ hΓ₂
        (lawO F pd₁ Γ.RJ) hregO₁ (Tower.TowerData.cwt T₁) (cwt_centreWeightOK T₁)
        (T₁.pl.manStart (k + 1)) e htm₁.le hm₁e (heτ.trans hτ₁) (heτ.trans hτ₂)
          (fun s hs ↦ hw.1 s (hw₁ ▸ hs)) (fun s hs ↦ hw.2 s (hw₁ ▸ hs))
        (fun t ht ↦ open₁ 0 Γ.box.sigLo e hm₁e (heτ.trans hτ₁) hnc₁ t ht)
        (fun t ht ↦ by
          have := open₂ 0 Γ.box.sigLo e hm₂e (heτ.trans hτ₂) hnc₂ t ⟨hms ▸ ht.1, ht.2⟩
          rw [hlaw] at this
          exact this.congr_deriv (members_agree_aux_G0_cw F Kop Pr κc ops _ (Tower.TowerData.cwt T₂)
              (Tower.TowerData.cwt T₁) t _ _ fun m hm ↦ by
            rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
            · exact (hcwt m (by omega) t ⟨hm₁0.trans ht.1.le,
                  (ht.2.le.trans heτ).trans (le_min hτ₁ hτ₂)⟩).symm
            · have hm : m = k + 1 := by have hFk : F.k = k := rfl; omega
              subst hm
              exact (Tower.TowerData.cwt_congr_of_slow T₁ T₂ (k + 1) t fun _ ↦ by cas).symm))
    rcases lt_or_ge (T₂.pl.ofSlow k sv₂) τ with hbad | hgood
    · exfalso
      have heq : e = T₂.pl.ofSlow k sv₂ := min_eq_right hbad.le
      have hX : Crossed T₁ k sv₂ := by
        have hagree : ∀ s ∈ Icc 0 sv₂,
            overTilt (T₁.pl.psi0 (k + 1)) (flatControl s) (T₁.pl.childC k (T₁.pl.ofSlow k s)) =
            overTilt (T₂.pl.psi0 (k + 1)) (flatControl s) (T₂.pl.childC k (T₂.pl.ofSlow k s)) :=
              fun s hs ↦
          hβ s hs.1 hϖ₁' hϖ₂' hms hϖ (he.1 _ ⟨hm₁0.trans (hof0₁ s hs.1), by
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
  · rcases lt_or_ge τ (T.pl.t k) with hlt | hge
    · have hag := members_agree_aux_prefixAgree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ h₁ h₂
        (by unfold LayerParams.M; rw [show (T₁.pl.P (k + 1)).β = pn.β from h₁.2.1])
        (by unfold LayerParams.M; rw [show (T₂.pl.P (k + 1)).β = pn.β from h₂.2.1])
      obtain ⟨⟨aψ, af, ak, -⟩, ag, an⟩ := hag
      refine ⟨⟨fun t' ht' ↦ aψ t' (ht'.trans hlt.le), fun m hm t' ht' x ↦
          af m hm t' ⟨ht'.1, ht'.2.trans hlt.le⟩ x,
        fun m hm1 hm t' ht' ↦ ?_, fun hor ↦ ?_⟩, ag, fun t ht ↦ an t (ht.trans hlt.le)⟩
      · obtain ⟨hX, hk'⟩ := ak m hm1 hm t' ⟨ht'.1, ht'.2.trans hlt.le⟩
        exact ⟨hX, fun s hs ↦ hk' s ⟨hs.1, hs.2.trans hlt.le⟩⟩
      · exfalso
        rcases hor with h | h
        · exact absurd (htm₁.trans_le h) (not_lt.2 hlt.le)
        · exact absurd (htm₂.trans_le h) (not_lt.2 hlt.le)
    · obtain ⟨hZ, hυ⟩ := CORE τ hge (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hcr
      exact members_agree_aux_agree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ Γ h₁ hΓ₁ h₂
          hΓ₂ dict₁ dict₂ τ
        (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hge hZ hυ
        (fun hor ↦ HIT τ (hτ.trans (min_le_left _ _)) (hτ.trans (min_le_right _ _)) hZ hor)
  · set τ : ℝ := T₁.pl.ofSlow k sv with hτdef
    have hcr : ∀ sv' : ℝ, Crossed T₁ k sv' → τ ≤ T₁.pl.ofSlow k sv' := fun sv' h' ↦ by
      rw [hτdef, crossed_unique T₁ k hX h']
    have hτ₁ : τ ≤ t₁ := hle.trans (min_le_left _ _)
    have hτ₂ : τ ≤ t₂ := hle.trans (min_le_right _ _)
    have hϖ₁' := hϖ₁ (hmst.trans (min_le_left _ _))
    obtain ⟨_, hofmono₁, hof0₁⟩ := slowfacts T₁.pl hϖ₁'
    have hm₁τ : T₁.pl.manStart (k + 1) ≤ τ := hof0₁ sv hX.1.le
    have hkτ : T.pl.t k ≤ τ := htm₁.le.trans hm₁τ
    obtain ⟨hZ, -⟩ := CORE τ hkτ hτ₁ hτ₂ hcr
    have hms := HIT τ hτ₁ hτ₂ hZ (Or.inl hm₁τ)
    have hϖ₂' := hϖ₂ ((hms ▸ hm₁τ).trans hτ₂)
    have hAg : T₁.pl.Agrad k (T₁.pl.manStart (k + 1)) = T₂.pl.Agrad k (T₂.pl.manStart (k + 1)) := by
      rw [← hms]
      exact members_agree_aux_Agrad T T₁ T₂ b k pn Γ.box.Tera _ hp₁ hp₂ htm₁.le hmk
       (hZ _ ⟨hm₁0, hm₁τ⟩)
    have hϖ : T₁.pl.varpiS k = T₂.pl.varpiS k := by unfold Tower.TowerData.varpiS; rw [hψ0, hAg]
    have hofs : ∀ s, T₁.pl.ofSlow k s = T₂.pl.ofSlow k s := fun s ↦ by
      unfold Tower.TowerData.ofSlow; rw [hms, hϖ]
    have hβ' : ∀ s, s ≤ sv → overTilt (T₂.pl.psi0 (k + 1)) (flatControl s)
        (T₂.pl.childC k (T₂.pl.ofSlow k s)) =
        overTilt (T₁.pl.psi0 (k + 1)) (flatControl s) (T₁.pl.childC k (T₁.pl.ofSlow k s)) := by
      intro s hs
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [BoussinesqBlowup.Evolution.Tower.run_solvesStagePost_aux_beta_nonpos _ _ s hs0,
            BoussinesqBlowup.Evolution.Tower.run_solvesStagePost_aux_beta_nonpos _ _ s hs0]
      · exact (hβ s hs0.le hϖ₁' hϖ₂' hms hϖ
            (hZ _ ⟨hm₁0.trans (hof0₁ s hs0.le), hofmono₁.monotone hs⟩)).symm
    refine ⟨⟨hX.1, fun s hs ↦ by
      rw [hβ' s hs.2.le]; exact hX.2.1 s hs, by rw [hβ' sv le_rfl]; exact hX.2.2⟩,
      ?_, (hofs sv).symm, hϖ.symm, hψ0.symm, hms.symm⟩
    change HasDerivWithinAt (fun s ↦
        overTilt (T₂.pl.psi0 (k + 1)) (flatControl s) (T₂.pl.childC k (T₂.pl.ofSlow k s))) σv
      (Iic sv) sv
    exact (show HasDerivWithinAt (fun s ↦
        overTilt (T₁.pl.psi0 (k + 1)) (flatControl s) (T₁.pl.childC k (T₁.pl.ofSlow k s)))
      σv (Iic sv) sv from hS).congr (fun s hs ↦ hβ' s hs) (hβ' sv le_rfl)

/-- Two members of the stage family agree up to the crossing, and their crossing data (slow time,
slope, `varpiS`, `psi0` and manoeuvre start) coincide. -/
theorem members_agree_preCrossing {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ) (Γ : StepConsts k)
    (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k c₁
      pn.β pn.Λ pn.aPrev t₁) (hB₁ : T₁.BaseOKRing Cg b)
      (hΓ₁ : StepFactsCore Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k c₂
      pn.β pn.Λ pn.aPrev t₂) (hB₂ : T₂.BaseOKRing Cg b)
      (hΓ₂ : StepFactsCore Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (hcwt : ∀ m, m ≤ k → ∀ t ∈ Icc 0 (min t₁ t₂), Tower.TowerData.cwt T₁ m t =
      Tower.TowerData.cwt T₂ m t) :
    (∀ τ : ℝ, τ ≤ min t₁ t₂ → (∀ sv : ℝ, Crossed T₁ k sv → τ ≤ T₁.pl.ofSlow k sv) →
      RunsAgreeUpTo T₁ T₂ k τ) ∧
    (∀ sv σv : ℝ, T₁.pl.manStart (k + 1) ≤ min t₁ t₂ → Crossed T₁ k sv → CrossSlope T₁ k sv σv →
      T₁.pl.ofSlow k sv ≤ min t₁ t₂ →
      Crossed T₂ k sv ∧ CrossSlope T₂ k sv σv ∧ T₂.pl.ofSlow k sv = T₁.pl.ofSlow k sv ∧
      T₂.pl.varpiS k = T₁.pl.varpiS k ∧
        T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) ∧ T₂.pl.manStart (k + 1) =
          T₁.pl.manStart (k + 1)) := by
  have htk₁ : T.pl.t k ≤ t₁ := h₁.2.2.2.1
  have htk₂ : T.pl.t k ≤ t₂ := h₂.2.2.2.1
  have hJ₁ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) t i‖ < Γ.RJ :=
    fun t ht i ↦ by have := (hΓ₁.gradJ t ht i).2; linarith [hΓ₁.ρ_pos]
  have hJ₂ : ∀ t ∈ Icc (T.pl.t k) t₂, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) t i‖ < Γ.RJ :=
    fun t ht i ↦ by have := (hΓ₂.gradJ t ht i).2; linarith [hΓ₂.ρ_pos]
  have pre₁ := run_solvesStagePre Cg Kop hK χ₀ hχ ηc T T₁ b hηb k pn c₁ t₁ Γ h₁ hB₁ hΓ₁ hJ₁
  have pre₂ := run_solvesStagePre Cg Kop hK χ₀ hχ ηc T T₂ b hηb k pn c₂ t₂ Γ h₂ hB₂ hΓ₂ hJ₂
  obtain ⟨hb₁, hs₁, hl₁⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T₁ b hηb k pn c₁ t₁ Γ h₁ hB₁ hΓ₁ htk₁
  obtain ⟨hb₂, hs₂, hl₂⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T₂ b hηb k pn c₂ t₂ Γ h₂ hB₂ hΓ₂ htk₂
  exact members_agree_preCrossing_core Cg Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ pn.Λ pn.Λ Γ h₁
      hB₁ hΓ₁.toFrame pre₁
    ⟨hb₁, hs₁, fun n hn ↦ (hl₁ n (by omega)).2⟩ h₂ hB₂ hΓ₂.toFrame pre₂ ⟨hb₂, hs₂, fun n hn ↦
      (hl₂ n (by omega)).2⟩ hcwt

/-- The frame step facts at `t₀` restrict to any earlier time after the manoeuvre starts. -/
private theorem preCrossing_indep_upTo_aux_restrictF {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (T T' : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ τ : ℝ) (Γ : StepConsts k)
    (h : StepFactsFrame Kop χ₀ hχ T T' b k pn c t₀ Γ) (hτ : τ ∈ Icc (T.pl.t k) t₀)
    (hman : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ τ) :
    StepFactsFrame Kop χ₀ hχ T T' b k pn c τ Γ := by
  have hI : Icc (T.pl.t k) τ ⊆ Icc (T.pl.t k) t₀ := Icc_subset_Icc_right hτ.2
  have hI0 : Icc 0 τ ⊆ Icc 0 t₀ := Icc_subset_Icc_right hτ.2
  have htIn : ∀ n, n ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn n ≤ τ := fun n hn ↦ by
    have h1 := h.frameOK.tIn_mono n (k + 1) hn
    have h2 : (frameOf T b k pn Γ.box.Tera).tIn (k + 1) = T.pl.t k := by
      change T.pl.tIn (min (k + 1) (k + 1)) = _
      rw [min_self]
      change T.pl.t (k + 1 - 1) = _
      rw [Nat.add_sub_cancel]
    rw [h2] at h1; exact h1.trans hτ.1
  exact ⟨h.boxOK, h.r_pos, h.frameOK, h.tk_nonneg, by linarith [h.room, hτ.2], h.cont.mono hI0,
      fun s hs ↦ h.mem s (hI0 hs),
    ⟨htIn, h.histOK.Aflat, h.histOK.rate_cont.mono hI0, fun s hs ↦ h.histOK.rate_bd s (hI0 hs)⟩,
    fun hms ↦ h.psi0 (hms.trans hτ.2), h.psi_box, h.ρ_pos, fun s hs ↦ h.gradJ s (hI hs), fun s hs ↦
      h.den s (hI hs),
    fun s hs ↦ h.sigW_ok s (hI hs), fun s hs ↦ h.hist_rate s (hI0 hs), h.lipSmall,
      h.ρJ_pos, h.gradBound,
    fun hms ↦ h.varpi (hms.trans hτ.2), fun hms ↦ h.manStart (hms.trans hτ.2), h.D, fun s hs ↦
      h.level s (hI hs),
    fun s hs ↦ h.growth s (hI hs), h.steer_pos, h.tmono, fun sv hc hle ↦
      h.svCoast sv hc (hle.trans hτ.2),
    fun s hs ↦ h.psiAtSwitch s (hI hs), fun sv hc hle s hs ↦
      h.reads sv hc (hle.trans hτ.2) s ⟨hs.1, hs.2.trans hτ.2⟩,
    fun sv σv hc hle hd ↦ h.slope sv σv hc (hle.trans hτ.2) hd, hman⟩

/-- Before the crossing the run does not depend on the member: two partial runs agree up to
`min t₁ t₂` when neither has crossed. -/
theorem preCrossing_indep_upTo {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T₁ T₂ : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (htmono : StrictMonoOn T.pl.t {i | i ≤ k})
    (hmanle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k)
    (pn : LayerParams) (Λ₂ : ℝ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme) (t₁ t₂ : ℝ)
    (Γ : StepConsts k)
    (h₁ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k c₁
      pn.β pn.Λ pn.aPrev t₁) (hB₁ : T₁.BaseOKRing Cg b)
      (hΓ₁ : StepFactsCore Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ)
    (h₂ : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k
      c₂ pn.β Λ₂ pn.aPrev t₂) (hB₂ : T₂.BaseOKRing Cg b)
    (hpn₂ : T₂.pl.P (k + 1) = {pn with Λ := Λ₂})
    (hΓ₂F : StepFactsFrame Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ)
    (hcap₂ : min t₁ t₂ ≤ T₂.pl.ofSlow k (8 / 5))
    (hnoX : ∀ sv : ℝ, Crossed T₁ k sv → min t₁ t₂ ≤ T₁.pl.ofSlow k sv) :
    RunsAgreeUpTo T₁ T₂ k (min t₁ t₂) := by
  have htk₁ : T.pl.t k ≤ t₁ := h₁.2.2.2.1
  have htk₂ : T.pl.t k ≤ t₂ := h₂.2.2.2.1
  have hA₁ := h₁.1.pl
  have hA₂ := h₂.1.pl
  have hMpn₁ : (T₁.pl.P (k + 1)).M = pn.M := by rw [hΓ₁.pn_eq]
  have hMpn₂ : (T₂.pl.P (k + 1)).M = pn.M := by rw [hpn₂]; rfl
  rcases (le_min htk₁ htk₂).eq_or_lt with hdeg | hlt
  · rw [← hdeg]
    exact members_agree_aux_prefixAgree Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ t₂ h₁ h₂ hMpn₁ hMpn₂
  set τ : ℝ := min t₁ t₂
  have hτ₁ : τ ≤ t₁ := min_le_left _ _
  have hτt₂ : τ ≤ t₂ := min_le_right _ _
  have hτ₂ : τ ∈ Icc (T.pl.t k) t₂ := ⟨hlt.le, hτt₂⟩
  have hFtIn : ∀ j, j ≤ k + 1 → (frameOf T b k pn Γ.box.Tera).tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    have := hΓ₂F.frameOK.tIn_mono m (k + 1) hm
    rw [hFtIn m hm, hFtIn (k + 1) le_rfl] at this
    exact this
  have htIn0 : ∀ m, m ≤ k + 1 → 0 ≤ T.pl.tIn m := fun m hm ↦ by
    rw [← hFtIn m hm]; exact (hΓ₂F.frameOK.tIn_mem m hm).1
  have hmsle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k := hmanle
  have hman₂ : ∀ m, 1 ≤ m → m ≤ k → T₂.pl.manStart m ≤ τ := fun m hm1 hm ↦ by
    rw [(hA₂.times m hm).2]; exact (hmsle m hm1 hm).trans hlt.le
  have hcwt : ∀ m, m ≤ k → ∀ t ∈ Icc 0 (min t₁ τ), Tower.TowerData.cwt T₁ m t =
      Tower.TowerData.cwt T₂ m t := by
    intro m hm t _
    refine Tower.TowerData.cwt_congr_of_slow T₁ T₂ m t fun h0 ↦ ?_
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 h0
    have hmk : m - 1 + 1 = m := by omega
    have hψ : T₁.pl.psi0 (m - 1 + 1) = T₂.pl.psi0 (m - 1 + 1) := by
      unfold Tower.TowerData.psi0; rw [hmk, (hA₁.params m hm).1, (hA₂.params m hm).1]
    have hms : T₁.pl.manStart (m - 1 + 1) = T₂.pl.manStart (m - 1 + 1) := by
      rw [hmk, (hA₁.times m hm).2, (hA₂.times m hm).2]
    have hag₁ := Tower.WindowKit.child_sweep_band_aux_agree T.pl T₁.pl k hA₁ htmono
    have hag₂ := Tower.WindowKit.child_sweep_band_aux_agree T.pl T₂.pl k hA₂ htmono
    have hAg : T₁.pl.Agrad (m - 1) (T₁.pl.manStart (m - 1 + 1)) =
        T₂.pl.Agrad (m - 1) (T₂.pl.manStart (m - 1 + 1)) := by
      rw [hmk, (hA₁.times m hm).2, (hA₂.times m hm).2,
          ((hag₁ (m - 1) (by omega)).1 _ (hmsle m hm1 hm)).2.2.2.2,
        ((hag₂ (m - 1) (by omega)).1 _ (hmsle m hm1 hm)).2.2.2.2]
    unfold Tower.TowerData.slow; rw [hψ, hAg, hms]
  obtain ⟨-, -, -, -, _, -, -, -, -, -, -, -, hψs₂, hψd₂, _, -, _, _, _, -⟩ := id h₂
  have hdiff : DifferentiableAt ℝ T₂.pl.ψ τ := by
    rcases hτt₂.eq_or_lt with he | hl
    · rw [he]; exact hψd₂.2.1
    · exact (hψs₂.differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (hΓ₁.tk_nonneg.trans_lt hlt) hl)
  have h₂' : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k c₂ pn.β
      Λ₂ pn.aPrev τ :=
    Tower.isPartialRun_restrict Kop hK χ₀ hχ ηc T T₂ b k c₂ t₂ τ h₂ htmono.monotoneOn
      (htIn0 1 (by omega)) hτ₂ hdiff
  have hΓ₂F' := preCrossing_indep_upTo_aux_restrictF Kop χ₀ hχ T T₂ b k pn c₂ t₂ τ Γ hΓ₂F hτ₂ hman₂
  have hJ₁ : ∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) t i‖ < Γ.RJ :=
    fun t ht i ↦ by have := (hΓ₁.gradJ t ht i).2; linarith [hΓ₁.ρ_pos]
  have hJ₂ : ∀ t ∈ Icc (T.pl.t k) τ, ∀ i : Fin (k + 1),
      ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) t i‖ < Γ.RJ :=
    fun t ht i ↦ by have := (hΓ₂F'.gradJ t ht i).2; linarith [hΓ₂F'.ρ_pos]
  have pre₁ := run_solvesStagePre Cg Kop hK χ₀ hχ ηc T T₁ b hηb k pn c₁ t₁ Γ h₁ hB₁ hΓ₁ hJ₁
  have hpn : ({({pn with Λ := Λ₂} : LayerParams) with Λ := pn.Λ} : LayerParams) =
      pn := by cases pn; rfl
  have pre₂ : SolvesStagePre Kop χ₀ hχ T T₂ b k pn c₂ τ Γ := by
    have := run_solvesStagePre_crossFrame Cg Kop hK χ₀ hχ ηc T T₂ b hηb k {pn with Λ := Λ₂} pn.Λ c₂
        τ Γ h₂' hB₂ hpn₂
      (by rw [hpn]; exact hΓ₂F') (by rw [hpn]; exact hJ₂) hcap₂
    rw [hpn] at this; exact this
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hkin₂, -, hsteer₂, hreal₂, hNK₂, -⟩ := id h₂'
  obtain ⟨hb₁, hs₁, hl₁⟩ :=
    run_solvesStagePre_aux_hist Cg Kop hK χ₀ hχ ηc T T₁ b hηb k pn c₁ t₁ Γ h₁ hB₁ hΓ₁ htk₁
  have hτT : τ ≤ Γ.box.Tera := by linarith [hΓ₂F'.room, hΓ₂F'.r_pos]
  have htInTT : ∀ j, j ≤ k + 1 → T.pl.tIn j = T₂.pl.tIn j := fun j hj ↦ by
    change T.pl.t (j - 1) = T₂.pl.t (j - 1); exact ((hA₂.times (j - 1) (by omega)).1).symm
  have ht00 : T.pl.tIn 0 = 0 := by
    change T.pl.t (0 - 1) = 0
    rw [show (0 - 1 : ℕ) = 0 from rfl, ← (hA₂.times 0 (Nat.zero_le _)).1]; exact hB₂.t_zero
  have hbaseT : T.pl.base = T₂.pl.base := hA₂.base.symm
  have hPk : ∀ m, 1 ≤ m → m ≤ k → (frameOf T b k pn Γ.box.Tera).P m = T₂.pl.P m := fun m _ hm ↦ by
    change (if m ≤ k then T.pl.P m else pn) = T₂.pl.P m
    rw [ite_eq_left hm]; exact ((hA₂.params m hm).1).symm
  have hfr : ∀ m, 1 ≤ m → m ≤ k → T.pl.frameAt m = T₂.pl.frameAt m := fun m _ hm ↦ by
    have ht' : T.pl.tIn m = T₂.pl.tIn m := htInTT m (by omega)
    have hle' : T.pl.tIn m ≤ T.pl.t k := htInle m (by omega)
    unfold Tower.TowerData.frameAt
    split_ifs with h1'
    · simp
    · have hX := ((hA₂.fields (m - 1) (by omega) (T.pl.tIn m) hle').2.2.2)
      rw [← ht', hX]
  have hcocy := fun m (h1 : 1 ≤ m) (hm : m ≤ k) ↦ (hkin₂ m h1 (by omega)).2.2
  have hnodes : ∀ m, m ≤ k + 1 → ∀ s ∈ Icc (T₂.pl.tIn m) τ,
      HasDerivWithinAt (T₂.node m) (T₂.Vlt m s (T₂.nodeRel m s)) (Icc (T₂.pl.tIn m) τ) s :=
        fun m hm s hs ↦
    hNK₂.nodes m hm s hs ((htIn0 m hm).trans (by rw [htInTT m hm]; exact hs.1))
  obtain ⟨hb₂, hs₂, hl₂, -⟩ :=
    run_solvesStagePre_aux_histL Cg Kop χ₀ hχ ηc T T₂ b hηb k pn Γ τ (T.pl.t k) k
    (by omega) hΓ₂F'.frameOK hτT hlt (fun m hm ↦ htInle m (by omega)) ht00
      (fun j hj ↦ htInTT j (by omega)) hbaseT hPk hfr hB₂ hsteer₂
    (fun m h1 hm ↦ hreal₂ m h1 (by omega)) hcocy (fun m hm ↦ hnodes m (by omega))
    (fun m hm ↦ hNK₂.nodes_cont m (by omega))
    (fun j hj u hu ↦
      (congrArg g.NodeOK ((historyOf_reads_fields Pr T T₂ b k pn Γ.box.Tera u).2.2.2.2.1 ⟨j,
        by show j < k + 2; omega⟩)).mp
      ((hΓ₂F'.mem u hu (mem_closedBall_self hΓ₂F'.r_pos.le)).2.2.2.2.1 ⟨j,
        by change j < k + 2; omega⟩))
  have hcore := members_agree_preCrossing_core Cg Kop hK χ₀ hχ ηc T T₁ T₂ b k pn c₁ c₂ t₁ τ pn.Λ Λ₂
      Γ h₁ hB₁ hΓ₁.toFrame pre₁
    ⟨hb₁, hs₁, fun n hn ↦ (hl₁ n (by omega)).2⟩ h₂' hB₂ hΓ₂F' pre₂ ⟨hb₂, hs₂,
      fun n hn ↦ (hl₂ n hn).2⟩ hcwt
  exact hcore.1 τ (le_min hτ₁ le_rfl) hnoX

end Evolution
end Ring
end EulerBlowup
