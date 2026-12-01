/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields
public import BoussinesqBlowup.Layer.Strain

/-!
# Stage runs solve the tower equation

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `run_solvesStagePost_aux_beta_nonpos`: The over-tilt vanishes at nonpositive slow times, where the
  flat control is off.
* `volterra_dist_le_of_Ioo`: Stability for Volterra equations known on the open interval.
* `volterra_unique_of_Ioo`: Uniqueness for Volterra equations known on the open interval.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer PDE

/-- The over-tilt vanishes at nonpositive slow times, where the flat control is off. -/
theorem run_solvesStagePost_aux_beta_nonpos (ψ₀ C s : ℝ) (hs : s ≤ 0) :
    overTilt ψ₀ (flatControl s) C = 0 := by
  have : flatStep s = 0 := by
    unfold flatStep
    rw [max_eq_right hs, min_eq_left zero_le_one, intervalIntegral.integral_same, zero_div]
  unfold overTilt flatControl
  rw [this, mul_zero, Real.tan_zero, mul_zero, zero_div]

/-- Stability for Volterra equations known on the open interval. If `f₁` and `f₂` share their
history before `t₀`, solve `f' = G₁(t, f)` and `f' = G₂(t, f)` on `(t₀, T)`, `G₁` is `L`-Lipschitz
in the history and `‖G₁ - G₂‖ ≤ ε` along `f₂`, then `‖f₁ t - f₂ t‖ ≤ ε (t - t₀) e^{L (t - t₀)}` on
`[t₀, T]`. -/
theorem volterra_dist_le_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G₁ G₂ : ℝ → (ℝ → E) → E}
    {a t₀ T : ℝ} {h : ℝ → E} {S : Set E} {L ε : ℝ} (ha : a ≤ t₀) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hlip : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖G₁ t f - G₁ t g‖ ≤ L * C)
    {f₁ f₂ : ℝ → E} (hf₁ : Kit.VolterraAdm a t₀ T h S f₁) (hf₂ : Kit.VolterraAdm a t₀ T h S f₂)
    (hclose : ∀ t ∈ Icc t₀ T, ‖G₁ t f₂ - G₂ t f₂‖ ≤ ε)
    (hf₁' : ∀ t ∈ Ioo t₀ T, HasDerivAt f₁ (G₁ t f₁) t)
    (hf₂' : ∀ t ∈ Ioo t₀ T, HasDerivAt f₂ (G₂ t f₂) t) :
    ∀ t ∈ Icc t₀ T, ‖f₁ t - f₂ t‖ ≤ ε * (t - t₀) * Real.exp (L * (t - t₀)) := by
  rcases le_or_gt t₀ T with hT | hT
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  set φ : ℝ → E := fun t ↦ f₁ t - f₂ t with hφ
  have hφ0 : φ t₀ = 0 := by
    simp only [hφ, hf₁.hist t₀ ⟨ha, le_rfl⟩, hf₂.hist t₀ ⟨ha, le_rfl⟩, sub_self]
  have hφc : ContinuousOn φ (Icc t₀ T) :=
    (hf₁.cont.mono (Icc_subset_Icc_left ha)).sub (hf₂.cont.mono (Icc_subset_Icc_left ha))
  have hφ' : ∀ t ∈ Ioo t₀ T, HasDerivWithinAt φ (G₁ t f₁ - G₂ t f₂) (Icc t₀ T) t :=
    fun t ht ↦ ((hf₁' t ht).sub (hf₂' t ht)).hasDerivWithinAt
  have dbound : ∀ w ∈ Icc t₀ T, ∀ C, (∀ y ∈ Icc t₀ w, ‖φ y‖ ≤ C) → ‖G₁ w f₁ - G₂ w f₂‖ ≤
      L * C + ε := by
    intro w hw C hC
    calc ‖G₁ w f₁ - G₂ w f₂‖ = ‖(G₁ w f₁ - G₁ w f₂) + (G₁ w f₂ - G₂ w f₂)‖ := by congr 1; abel
      _ ≤ ‖G₁ w f₁ - G₁ w f₂‖ + ‖G₁ w f₂ - G₂ w f₂‖ := norm_add_le _ _
      _ ≤ L * C + ε := add_le_add (hlip f₁ f₂ hf₁ hf₂ w hw C hC) (hclose w hw)
  have main : ∀ η > 0, ∀ t ∈ Icc t₀ T, ‖φ t‖ ≤
      ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀)) := by
    intro η hη
    have hBderiv : ∀ x, HasDerivAt (fun x ↦ ((ε + η) * x + η) * Real.exp (L * x))
        ((ε + η) * Real.exp (L * x) + L * (((ε + η) * x + η) * Real.exp (L * x))) x := by
      intro x
      have h1 : HasDerivAt (fun x ↦ (ε + η) * x + η) (ε + η) x := by cas
      have h2 : HasDerivAt (fun x ↦ Real.exp (L * x)) (Real.exp (L * x) * L) x := by cas
      have h3 : HasDerivAt (fun x ↦ ((ε + η) * x + η) * Real.exp (L * x))
          ((ε + η) * Real.exp (L * x) + ((ε + η) * x + η) * (Real.exp (L * x) * L)) x := h1.mul h2
      exact h3.congr_deriv (by ring)
    have hBnn : ∀ x, 0 ≤ x → 0 ≤ ((ε + η) * x + η) * Real.exp (L * x) := fun x hx ↦ by positivity
    have hBmono : ∀ x y, 0 ≤ x → x ≤ y →
        ((ε + η) * x + η) * Real.exp (L * x) ≤ ((ε + η) * y + η) * Real.exp (L * y) := by
      intro x y hx hxy
      have h1 : (ε + η) * x + η ≤ (ε + η) * y + η := by nlinarith
      have h2 : Real.exp (L * x) ≤ Real.exp (L * y) := Real.exp_le_exp.2 (by nlinarith)
      have hy : 0 ≤ y := hx.trans hxy
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hBη : ∀ x, 0 ≤ x → η ≤ ((ε + η) * x + η) * Real.exp (L * x) := fun x hx ↦ by
      have h3 : 1 ≤ Real.exp (L * x) := Real.one_le_exp (mul_nonneg hL hx)
      nlinarith [mul_nonneg (add_nonneg hε hη.le) hx]
    obtain ⟨κ₀, hκ₀, hκ₀φ⟩ := Metric.continuousWithinAt_iff.1 (hφc t₀ ⟨le_rfl, hT⟩) η hη
    set t₁ : ℝ := min T (t₀ + κ₀ / 2)
    have ht₀₁ : t₀ ≤ t₁ := le_min hT (by linarith)
    have ht₁T : t₁ ≤ T := min_le_left _ _
    have hinit : ∀ y ∈ Icc t₀ t₁, ‖φ y‖ ≤ η := by
      intro y hy
      have hyT : y ∈ Icc t₀ T := ⟨hy.1, hy.2.trans ht₁T⟩
      have hd : dist y t₀ < κ₀ := by
        rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)]
        have : y ≤ t₀ + κ₀ / 2 := hy.2.trans (min_le_right _ _)
        linarith
      have := hκ₀φ hyT hd
      rw [hφ0, dist_zero_right] at this
      exact this.le
    rcases eq_or_lt_of_le hT with hTeq | hTlt
    · intro t ht
      have : t = t₀ := le_antisymm (hTeq ▸ ht.2) ht.1
      rw [this, hφ0, norm_zero]; exact hBnn _ (by simp)
    have ht₀₁' : t₀ < t₁ := lt_min hTlt (by linarith)
    set A : Set ℝ := {x | ‖φ x‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀))} with hA
    have hAcl : IsClosed (A ∩ Icc t₁ T) := by
      have hc : ContinuousOn (fun x ↦ ‖φ x‖ - ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)))
          (Icc t₁ T) := by
        apply (hφc.mono (Icc_subset_Icc_left ht₀₁)).norm.sub
        exact Continuous.continuousOn (by fun_prop)
      have : A ∩ Icc t₁ T = Icc t₁ T ∩
          (fun x ↦ ‖φ x‖ - ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀))) ⁻¹' Iic 0 := by
        ext x
        simp only [hA, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
        tauto
      rw [this]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁A : t₁ ∈ A := (hinit t₁ ⟨ht₀₁, le_rfl⟩).trans (hBη _ (sub_nonneg.2 ht₀₁))
    have key : Icc t₁ T ⊆ A := by
      apply hAcl.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ht₁A
      intro x hx hAx
      have hγpos : 0 < η / (L + 1) := by positivity
      have hLγ : L * (η / (L + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have hxT : x ∈ Icc t₀ T := ⟨ht₀₁.trans hx.1, hx.2.le⟩
      obtain ⟨κ, hκ, hκφ⟩ := Metric.continuousWithinAt_iff.1 (hφc x hxT) _ hγpos
      have hxx₁ : x < min T (x + κ / 2) := lt_min hx.2 (by linarith)
      have hx₁T : min T (x + κ / 2) ≤ T := min_le_left _ _
      have hnear : ∀ y ∈ Icc x (min T (x + κ / 2)),
          ‖φ y‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)) + η / (L + 1) := by
        intro y hy
        have hyT : y ∈ Icc t₀ T := ⟨hxT.1.trans hy.1, hy.2.trans hx₁T⟩
        have hd : dist y x < κ := by
          rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy.1)]
          have : y ≤ x + κ / 2 := hy.2.trans (min_le_right _ _)
          linarith
        have := hκφ hyT hd
        rw [dist_eq_norm] at this
        calc ‖φ y‖ = ‖φ x + (φ y - φ x)‖ := by congr 1; abel
          _ ≤ ‖φ x‖ + ‖φ y - φ x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add (hAx ⟨hx.1, le_rfl⟩) this.le
      have claim : ∀ w ∈ Icc x (min T (x + κ / 2)),
          ‖φ w‖ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) := by
        intro w hw
        refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f' := fun w ↦ G₁ w f₁ - G₂ w f₂)
          (B := fun w ↦ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)))
          (B' := fun w ↦ (ε + η) * Real.exp (L * (w - t₀)) +
            L * (((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀))))
          (hφc.mono (Icc_subset_Icc hxT.1 hx₁T)) (fun w hw ↦ ?_) (hAx ⟨hx.1, le_rfl⟩) (fun w ↦ ?_)
          (fun w hw ↦ ?_) hw
        · have hwO : w ∈ Ioo t₀ T := ⟨ht₀₁'.trans_le (hx.1.trans hw.1), hw.2.trans_le hx₁T⟩
          exact (hφ' w hwO).mono_of_mem_nhdsWithin
            (mem_of_superset (Icc_mem_nhdsGE hwO.2) (Icc_subset_Icc_left hwO.1.le))
        · have := (hBderiv (w - t₀)).comp w ((hasDerivAt_id w).sub_const t₀)
          simpa [Function.comp_def] using this
        · have hwT : w ∈ Icc t₀ T := ⟨hxT.1.trans hw.1, hw.2.le.trans hx₁T⟩
          have hC : ∀ y ∈ Icc t₀ w,
              ‖φ y‖ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) + η / (L + 1) := by
            intro y hy
            rcases le_or_gt y t₁ with hy₁ | hy₁
            · calc ‖φ y‖ ≤ η := hinit y ⟨hy.1, hy₁⟩
                _ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) := hBη _ (sub_nonneg.2 hwT.1)
                _ ≤ _ := le_add_of_nonneg_right hγpos.le
            rcases le_or_gt y x with hyx | hyx
            · calc ‖φ y‖ ≤ ((ε + η) * (y - t₀) + η) * Real.exp (L * (y - t₀)) := hAx ⟨hy₁.le, hyx⟩
                _ ≤ ((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)) :=
                  hBmono _ _ (sub_nonneg.2 hy.1) (sub_le_sub_right hy.2 _)
                _ ≤ _ := le_add_of_nonneg_right hγpos.le
            · calc ‖φ y‖ ≤ ((ε + η) * (x - t₀) + η) * Real.exp (L * (x - t₀)) + η / (L + 1) :=
                  hnear y ⟨hyx.le, hy.2.trans hw.2.le⟩
                _ ≤ _ := by
                  have := hBmono _ _ (sub_nonneg.2 hxT.1) (sub_le_sub_right hw.1 t₀)
                  linarith
          have h1 := dbound w hwT _ hC
          have h3 : 1 ≤ Real.exp (L * (w - t₀)) :=
            Real.one_le_exp (mul_nonneg hL (sub_nonneg.2 hwT.1))
          have h2 : ε + η ≤ (ε + η) * Real.exp (L * (w - t₀)) := by nlinarith
          change ‖G₁ w f₁ - G₂ w f₂‖ ≤ (ε + η) * Real.exp (L * (w - t₀)) +
            L * (((ε + η) * (w - t₀) + η) * Real.exp (L * (w - t₀)))
          nlinarith [h1, h2, hLγ, hBnn (w - t₀) (sub_nonneg.2 hwT.1)]
      apply mem_of_superset (Ioo_mem_nhdsGT hxx₁)
      intro z hz
      exact claim z ⟨hz.1.le, hz.2.le⟩
    intro t ht
    rcases le_or_gt t t₁ with htt | htt
    · exact (hinit t ⟨ht.1, htt⟩).trans (hBη _ (sub_nonneg.2 ht.1))
    · exact key ⟨htt.le, ht.2⟩
  intro t ht
  have hcont : Continuous fun η : ℝ ↦ ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀)) := by
    fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ ((ε + η) * (t - t₀) + η) * Real.exp (L * (t - t₀))) (𝓝[>] 0)
      (𝓝 (ε * (t - t₀) * Real.exp (L * (t - t₀)))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦ main η hη t ht)

/-- Uniqueness for Volterra equations known on the open interval. Two admissible paths with the same
history that solve `f' = G(t, f)` on `(t₀, T)`, for a field `G` that is Lipschitz in the history,
are equal on `[a, T]`. -/
theorem volterra_unique_of_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Gv : ℝ → (ℝ → E) → E}
    {a t₀ T : ℝ} {h : ℝ → E} {S : Set E} {L : ℝ} (ha : a ≤ t₀)
    (hlip : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖Gv t f - Gv t g‖ ≤ L * C)
    {f g : ℝ → E} (hf : Kit.VolterraAdm a t₀ T h S f) (hg : Kit.VolterraAdm a t₀ T h S g)
    (hf' : ∀ t ∈ Ioo t₀ T, HasDerivAt f (Gv t f) t)
    (hg' : ∀ t ∈ Ioo t₀ T, HasDerivAt g (Gv t g) t) :
    ∀ t ∈ Icc a T, f t = g t := by
  intro t ht
  rcases le_or_gt t t₀ with htt | htt
  · rw [hf.hist t ⟨ht.1, htt⟩, hg.hist t ⟨ht.1, htt⟩]
  have hlip' : ∀ f g : ℝ → E, Kit.VolterraAdm a t₀ T h S f → Kit.VolterraAdm a t₀ T h S g →
      ∀ t ∈ Icc t₀ T, ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g s‖ ≤ C) → ‖Gv t f - Gv t g‖ ≤
        max L 0 * C := by
    intro f g hf hg t ht C hC
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
    exact (hlip f g hf hg t ht C hC).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hC0)
  have := volterra_dist_le_of_Ioo (G₂ := Gv) ha (le_max_right L 0) le_rfl hlip' hf hg
    (fun t _ ↦ by simp) hf' hg' t ⟨htt.le, ht.2⟩
  simpa [sub_eq_zero] using this

end Tower
end Evolution
end BoussinesqBlowup
