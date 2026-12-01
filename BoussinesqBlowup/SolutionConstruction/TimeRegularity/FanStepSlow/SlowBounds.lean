/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanStepSlow.Riccati

/-!
# Slow time bounds on the reduced coordinates

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `fan_step_slow_aux_slowify`: Real time bounds `C varpi^i` on `F` give slow time bounds `C` on `f =
  F ∘ ofSlow`.
* `fan_step_slow_aux_compose`: The reduced coordinates and dressing errors as compositions with
  `ofSlow`.
* `fan_step_slow_aux_rawLab_eq`: `realRaw` unfolded at the time `ofSlow s`.
* `fan_step_slow_aux_bdd_add_const`: Adding a constant adds `|c|` to the weighted bound.
* `fan_step_slow_aux_eq_endpt`: Continuous functions equal on `[0, S)` are equal on `[0, S]`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- Real time bounds `C varpi^i` on `F` give slow time bounds `C` on `f = F ∘ ofSlow`. -/
theorem fan_step_slow_aux_slowify (T : TowerData κ Pr) (k : ℕ) (hϖ : 0 < T.varpiS k)
    (hms : T.manStart (k + 1) < T.t (k + 1)) (F f : ℝ → ℝ)
    (hfF : ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))), f s = F (T.ofSlow k s))
    (hF : ContDiffOn ℝ ∞ F (Icc (T.manStart (k + 1)) (T.t (k + 1)))) (i : ℕ) (C : ℝ)
    (hB : ∀ b', T.manStart (k + 1) < b' → b' < T.t (k + 1) → ∀ t ∈ Icc (T.manStart (k + 1)) b',
      |iteratedDerivWithin i F (Icc (T.manStart (k + 1)) b') t| ≤ C * T.varpiS k ^ i) :
    ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
          |iteratedDerivWithin i f (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C := by
  set ms := T.manStart (k + 1)
  set b := T.t (k + 1)
  set ϖ := T.varpiS k
  have hslow : ∀ u, T.slow k u = ϖ * (u - ms) := fun u ↦ by rfl
  have hofslow : ∀ s, T.ofSlow k s = ms + s / ϖ := fun s ↦ rfl
  have hS : T.slow k b = ϖ * (b - ms) := hslow b
  have hSpos : 0 < T.slow k b := by rw [hS]; exact mul_pos hϖ (by linarith)
  have hmaps : MapsTo (T.ofSlow k) (Icc 0 (T.slow k b)) (Icc ms b) := by
    intro s hs
    rw [hofslow]
    have h1 : 0 ≤ s / ϖ := div_nonneg hs.1 hϖ.le
    have h2 : s / ϖ ≤ b - ms := by
      rw [div_le_iff₀ hϖ]; have := hs.2; rw [hS] at this; linarith
    exact ⟨by linarith, by linarith⟩
  have hof : ContDiff ℝ ∞ (T.ofSlow k) := by
    have : T.ofSlow k = fun s ↦ ms + s / ϖ := funext hofslow
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  have hg : ContDiffOn ℝ ∞ (fun s ↦ F (T.ofSlow k s)) (Icc 0 (T.slow k b)) :=
    hF.comp hof.contDiffOn hmaps
  have hinv : ∀ t', T.ofSlow k (ϖ * (t' - ms)) = t' := fun t' ↦ by grind
  intro s hs
  rw [iteratedDerivWithin_congr
      (show EqOn f (fun s ↦ F (T.ofSlow k s)) (Icc 0 (T.slow k b)) from hfF) hs]
  refine fan_step_slow_aux_endpt hSpos hg (fun S' hS'0 hS'S x hx ↦ ?_) s hs
  set b' := ms + S' / ϖ with hb'def
  have hb'1 : ms < b' := by rw [hb'def]; linarith [div_pos hS'0 hϖ]
  have hb'2 : b' < b := by
    rw [hb'def]
    have : S' / ϖ < b - ms := by rw [div_lt_iff₀ hϖ]; rw [hS] at hS'S; linarith
    linarith
  have hS'eq : S' = ϖ * (b' - ms) := by rw [hb'def]; field_simp; ring
  have hg' : ContDiffOn ℝ ∞ (fun s ↦ F (T.ofSlow k s)) (Icc 0 (ϖ * (b' - ms))) :=
    hg.mono (Icc_subset_Icc le_rfl (by rw [← hS'eq]; exact hS'S.le))
  rw [hS'eq] at hx ⊢
  refine fan_step_slow_aux_toSlow ϖ ms b' C hϖ hb'1 i (fun s ↦ F (T.ofSlow k s)) hg'
      (fun t ht ↦ ?_) x hx
  have hEq : EqOn (fun t' ↦ F (T.ofSlow k (ϖ * (t' - ms)))) F (Icc ms b') := fun t' _ ↦ by grind
  change |iteratedDerivWithin i (fun t' ↦ F (T.ofSlow k (ϖ * (t' - ms)))) (Icc ms b') t| ≤ C * ϖ ^ i
  rw [iteratedDerivWithin_congr hEq ht]
  exact hB b' hb'1 hb'2 t ht

/-- The reduced coordinates and dressing errors as compositions with `ofSlow`. -/
theorem fan_step_slow_aux_compose (T : TowerData κ Pr) (k : ℕ) :
    (∀ s, T.zOf k s 0 = T.childC k (T.ofSlow k s)) ∧
    (∀ s, T.zOf k s 1 = (T.Omega k (T.ofSlow k s) - T.Omega k (T.manStart (k + 1))) /
      Real.sqrt (κ * T.Agrad k (T.manStart (k + 1)))) ∧
    (∀ s, T.realEps1 k s = T.Agrad k (T.ofSlow k s) / T.Agrad k (T.manStart (k + 1)) - 1) ∧
    (∀ (a' b' s : ℝ), a' < b' → T.ofSlow k s ∈ Icc a' b' →
      HasDerivWithinAt (T.childC k) (T.psi0 (k + 1) * T.realRaw k s) (Icc a' b') (T.ofSlow k s) →
      T.realEta k s = derivWithin (T.childC k) (Icc a' b') (T.ofSlow k s) /
        T.varpiS k - T.zOf k s 1 -
        T.realLam k s * T.childC k (T.ofSlow k s)) := by
  refine ⟨fun s ↦ by simp only [TowerData.zOf, Matrix.cons_val_zero],
    fun s ↦ by simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero],
      fun s ↦ rfl, ?_⟩
  intro a' b' s hab ht hC'
  rw [hC'.derivWithin (uniqueDiffOn_Icc hab _ ht)]
  simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero]
  unfold TowerData.realEta
  rfl

/-- `realRaw` unfolded at the time `ofSlow s`. -/
theorem fan_step_slow_aux_rawLab_eq (T : TowerData κ Pr) (k : ℕ) (s : ℝ) :
    T.realRaw k s = (fun t ↦ ((-(inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (T.xiN k t))) -
            inner ℝ (T.Dlt k t (T.xiN (k + 1) t)) (T.xiN k t)) *
              inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) -
        inner ℝ (T.xiN (k + 1) t) (T.xiN k t) *
          (inner ℝ (T.xiN (k + 1) t) (T.Dlt (k + 1) t (perp (T.xiN k t))) -
            inner ℝ (T.Dlt k t (perp (T.xiN (k + 1) t))) (T.xiN k t))) /
      inner ℝ (perp (T.xiN (k + 1) t)) (T.xiN k t) ^ 2) (T.ofSlow k s) := by rfl

/-- Adding a constant adds `|c|` to the weighted bound. -/
theorem fan_step_slow_aux_bdd_add_const {F c : ℝ} {W : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} {a b : ℝ}
    (h : Kit.Weight.Bdd F W n f (Icc a b)) (hpos : ∀ i, 0 < W i) (hW0 : 1 ≤ W 0) :
    Kit.Weight.Bdd (F + |c|) W n (fun z ↦ c + f z) (Icc a b) := by
  intro m hm x hx
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    have h1 := h 0 (Nat.zero_le _) x hx
    simp only [iteratedDerivWithin_zero] at h1 ⊢
    calc |c + f x| ≤ |c| + |f x| := abs_add_le _ _
      _ ≤ |c| * W 0 + F * W 0 := add_le_add (le_mul_of_one_le_right (abs_nonneg c) hW0) h1
      _ = (F + |c|) * W 0 := by ring
  · rw [iteratedDerivWithin_const_add hmpos]
    exact (h m hm x hx).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) (hpos m).le)

/-- Continuous functions equal on `[0, S)` are equal on `[0, S]`. -/
theorem fan_step_slow_aux_eq_endpt {f g : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hf : ContinuousOn f (Icc 0 S)) (hg : ContinuousOn g (Icc 0 S))
    (h : ∀ s ∈ Ico 0 S, f s = g s) : ∀ s ∈ Icc 0 S, f s = g s := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · subst heq
    have hmem : s ∈ closure (Ico 0 s) := by rw [closure_Ico hS.ne]; exact ⟨hS.le, le_rfl⟩
    have : (nhdsWithin s (Ico 0 s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hfc : Filter.Tendsto f (nhdsWithin s (Ico 0 s)) (nhds (f s)) :=
      ((hf s ⟨hS.le, le_rfl⟩).mono (fun y hy ↦ ⟨And.left hy, (And.right hy).le⟩)).tendsto
    have hgc : Filter.Tendsto g (nhdsWithin s (Ico 0 s)) (nhds (g s)) :=
      ((hg s ⟨hS.le, le_rfl⟩).mono (fun y hy ↦ ⟨And.left hy, (And.right hy).le⟩)).tendsto
    have hev : f =ᶠ[nhdsWithin s (Ico 0 s)] g := eventually_nhdsWithin_of_forall fun y hy ↦ h y hy
    exact tendsto_nhds_unique (hfc.congr' hev) hgc
  · exact h s ⟨hs.1, hlt⟩

end SolutionConstruction
end BoussinesqBlowup
