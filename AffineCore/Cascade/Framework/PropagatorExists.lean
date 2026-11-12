/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Duhamel

/-!
# Existence of the propagator

Every smooth matrix coefficient `A(t)` on the open time domain `(t0, T_*)` has a propagator: a
jointly smooth `R(t, τ)` with `R(τ, τ) = 1`, `∂_t R = A R` and the cocycle law (`PrePropagator`,
`exists_pre`). On the compact windows `[wlo k, whi k]` exhausting the domain the Boussinesq library
gives linear propagators. They agree where both are defined, and `glue` patches them together. With
a weighted bound the pre-propagator becomes a `Propagator` (`Propagator.of_pre`). `PrePropagator` is
defined in `AffineCore.Design.Statement.CascadeClasses`.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- A pre-propagator with a weighted bound is a propagator. -/
theorem Propagator.of_pre {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    (hA : ContDiffOn ℝ ∞ Acoef D.cdom) (h : PrePropagator D Acoef R) (hCR : 0 ≤ CR)
    (hb : ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤ CR * D.wt t / D.wt τ) :
    Propagator D Acoef R CR :=
  ⟨hA, h.smoothR, h.init, h.eqn, h.cocycle, hb, hCR⟩

end AffineCore.Framework.Cascade

namespace AffineCore.CascadeClasses.PrePropagator

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- Left end of the `k`-th window, `t0 + (t_in - t0) / (k + 2)`. -/
def wlo (D : Frame) (k : ℕ) : ℝ := D.t0 + (D.tin - D.t0) / (k + 2)
/-- Right end of the `k`-th window, `T_* - (T_* - t_in) / (k + 2)`. -/
def whi (D : Frame) (k : ℕ) : ℝ := D.Tstar - (D.Tstar - D.tin) / (k + 2)

/-- The left end lies after `t0`. -/
private theorem wlo_gt (D : Frame) (k : ℕ) : D.t0 < wlo D k := by
  unfold wlo; have := D.t0_lt_tin; have : (0 : ℝ) < k + 2 := by positivity
  exact lt_add_of_pos_right _ (div_pos (by linarith) this)

/-- The right end lies before `T_*`. -/
private theorem whi_lt (D : Frame) (k : ℕ) : whi D k < D.Tstar := by
  unfold whi; have := D.tin_lt_Tstar; have : (0 : ℝ) < k + 2 := by positivity
  exact sub_lt_self _ (div_pos (by linarith) this)

/-- The `k`-th compact window. -/
def win (D : Frame) (k : ℕ) : Set ℝ := Icc (wlo D k) (whi D k)

/-- Each window lies in the time domain. -/
theorem win_subset_cdom (D : Frame) (k : ℕ) : win D k ⊆ D.cdom :=
  fun _t ht ↦ ⟨(wlo_gt D k).trans_le ht.1, ht.2.trans_lt (whi_lt D k)⟩

/-- The left ends decrease. -/
private theorem wlo_anti (D : Frame) {k k' : ℕ} (h : k ≤ k') : wlo D k' ≤ wlo D k := by
  unfold wlo
  have := D.t0_lt_tin
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hk' : (k : ℝ) + 2 ≤ k' + 2 := by exact_mod_cast Nat.add_le_add_right h 2
  have := div_le_div_of_nonneg_left (by linarith : 0 ≤ D.tin - D.t0) hk hk'
  linarith

/-- The right ends increase. -/
private theorem whi_mono (D : Frame) {k k' : ℕ} (h : k ≤ k') : whi D k ≤ whi D k' := by
  unfold whi
  have := D.tin_lt_Tstar
  have hk : (0 : ℝ) < k + 2 := by positivity
  have hk' : (k : ℝ) + 2 ≤ k' + 2 := by exact_mod_cast Nat.add_le_add_right h 2
  have := div_le_div_of_nonneg_left (by linarith : 0 ≤ D.Tstar - D.tin) hk hk'
  linarith

/-- The windows increase. -/
private theorem win_mono (D : Frame) {k k' : ℕ} (h : k ≤ k') : win D k ⊆ win D k' :=
  Icc_subset_Icc (wlo_anti D h) (whi_mono D h)

/-- Every point of the time domain lies inside some window. -/
private theorem exists_win_nhds (D : Frame) {t : ℝ} (ht : t ∈ D.cdom) :
    ∃ k, wlo D k < t ∧ t < whi D k := by
  have h1 : 0 < t - D.t0 := by linarith [ht.1]
  have h2 : 0 < D.Tstar - t := by linarith [ht.2]
  obtain ⟨k, hk⟩ :=
    exists_nat_gt (max ((D.tin - D.t0) / (t - D.t0)) ((D.Tstar - D.tin) / (D.Tstar - t)))
  refine ⟨k, ?_, ?_⟩
  · unfold wlo
    have hk1 : (D.tin - D.t0) / (t - D.t0) < k + 2 := by grind
    have hpos : (0 : ℝ) < k + 2 := by positivity
    rw [div_lt_iff₀ h1] at hk1
    have : (D.tin - D.t0) / (k + 2) < t - D.t0 := by rw [div_lt_iff₀ hpos]; linarith
    linarith
  · unfold whi
    have hk1 : (D.Tstar - D.tin) / (D.Tstar - t) < k + 2 := by grind
    have hpos : (0 : ℝ) < k + 2 := by positivity
    rw [div_lt_iff₀ h2] at hk1
    have : (D.Tstar - D.tin) / (k + 2) < D.Tstar - t := by rw [div_lt_iff₀ hpos]; linarith
    linarith

/-- Any two points of the time domain lie inside a common window. -/
private theorem exists_win_nhds₂ (D : Frame) {t τ : ℝ} (ht : t ∈ D.cdom) (hτ : τ ∈ D.cdom) :
    ∃ k, (wlo D k < t ∧ t < whi D k) ∧ (wlo D k < τ ∧ τ < whi D k) := by
  obtain ⟨k1, h1⟩ := exists_win_nhds D ht
  obtain ⟨k2, h2⟩ := exists_win_nhds D hτ
  refine ⟨max k1 k2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (wlo_anti D (le_max_left _ _)).trans_lt h1.1
  · exact h1.2.trans_le (whi_mono D (le_max_left _ _))
  · exact (wlo_anti D (le_max_right _ _)).trans_lt h2.1
  · exact h2.2.trans_le (whi_mono D (le_max_right _ _))

/-- `A` is continuous on each window. -/
theorem contA {D : Frame} {Acoef : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ Acoef D.cdom) (k : ℕ) :
    ContinuousOn Acoef (win D k) := hA.continuousOn.mono (win_subset_cdom D k)

/-- On each window `A` has a linear propagator. -/
private theorem winProp_exists {D : Frame} {Acoef : ℝ → Mat2} (k : ℕ)
    (hAc : ContinuousOn Acoef (win D k)) :
    ∃ Φ, BoussinesqBlowup.Layer.IsLinPropagator Acoef (win D k) Φ :=
  BoussinesqBlowup.Layer.linPropagator_exists Acoef _ _ hAc

/-- A chosen propagator on the `k`-th window. -/
def winProp {D : Frame} {Acoef : ℝ → Mat2} (hAc : ∀ k, ContinuousOn Acoef (win D k)) (k : ℕ) :
    ℝ → ℝ → Mat2 :=
  Classical.choose (winProp_exists k (hAc k))

/-- The chosen propagator is a linear propagator on its window. -/
private theorem winProp_spec {D : Frame} {Acoef : ℝ → Mat2}
    (hAc : ∀ k, ContinuousOn Acoef (win D k)) (k : ℕ) :
    BoussinesqBlowup.Layer.IsLinPropagator Acoef (win D k) (winProp hAc k) :=
  Classical.choose_spec (winProp_exists k (hAc k))

/-- Propagators on nested windows agree on the smaller one. -/
private theorem winProp_agree {D : Frame} {Acoef : ℝ → Mat2}
    (hAc : ∀ k, ContinuousOn Acoef (win D k)) {k k' : ℕ} (h : k ≤ k')
    {t τ : ℝ} (ht : t ∈ win D k) (hτ : τ ∈ win D k) : winProp hAc k t τ = winProp hAc k' t τ := by
  have hsub := win_mono D h
  have hres : BoussinesqBlowup.Layer.IsLinPropagator Acoef (win D k) (winProp hAc k') :=
    ⟨fun s hs ↦ (winProp_spec hAc k').init s (hsub hs),
      fun s hs t ht ↦ ((winProp_spec hAc k').eqn s (hsub hs) t (hsub ht)).mono hsub⟩
  exact BoussinesqBlowup.Layer.linPropagator_unique Acoef _ _ (hAc k) _ _
      (winProp_spec hAc k) hres τ hτ t ht

open Classical in
/-- The glued propagator: the one of the first window containing both times. -/
@[expose] def glue {D : Frame} {Acoef : ℝ → Mat2} (hAc : ∀ k, ContinuousOn Acoef (win D k))
    (t τ : ℝ) : Mat2 :=
  if h : ∃ k, t ∈ win D k ∧ τ ∈ win D k then winProp hAc (Nat.find h) t τ
  else ContinuousLinearMap.id ℝ R2

/-- The glued propagator agrees with the window propagator on each window. -/
private theorem glue_eq {D : Frame} {Acoef : ℝ → Mat2} (hAc : ∀ k, ContinuousOn Acoef (win D k))
    {k : ℕ} {t τ : ℝ} (ht : t ∈ win D k)
    (hτ : τ ∈ win D k) : glue hAc t τ = winProp hAc k t τ := by
  classical
  have h : ∃ k, t ∈ win D k ∧ τ ∈ win D k := ⟨k, ht, hτ⟩
  unfold glue
  rw [dite_eq_left h]
  have hmin := Nat.find_spec h
  have hle : Nat.find h ≤ k := Nat.find_min' h ⟨ht, hτ⟩
  exact winProp_agree hAc hle hmin.1 hmin.2

/-- The glued propagator is a pre-propagator of `A` on the whole time domain. -/
theorem glue_pre {D : Frame} {Acoef : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ Acoef D.cdom) :
    PrePropagator D Acoef (glue (fun k ↦ contA hA k)) := by
  set hAc : ∀ k, ContinuousOn Acoef (win D k) := fun k ↦ contA hA k
  have hAk : ∀ k, ContDiffOn ℝ ∞ Acoef (win D k) := fun k ↦ hA.mono (win_subset_cdom D k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, h1, h2⟩ := exists_win_nhds₂ D hp.1 hp.2
    have hjoint := BoussinesqBlowup.Kit.linPropagator_contDiffOn_joint Acoef _ _ (hAk k) _
        (winProp_spec hAc k)
    have hnhds : win D k ×ˢ win D k ∈ 𝓝 p := by
      rw [show p = (p.1, p.2) from rfl]
      exact prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) (Icc_mem_nhds h2.1 h2.2)
    have hmem : p ∈ win D k ×ˢ win D k := ⟨⟨h1.1.le, h1.2.le⟩, ⟨h2.1.le, h2.2.le⟩⟩
    have hev : (fun q : ℝ × ℝ ↦ glue hAc q.1 q.2) =ᶠ[𝓝 p] fun q ↦ winProp hAc k q.1 q.2 :=
      Filter.eventuallyEq_of_mem hnhds (fun q hq ↦ glue_eq hAc hq.1 hq.2)
    exact (((hjoint p hmem).contDiffAt hnhds).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro τ hτ
    obtain ⟨k, h1⟩ := exists_win_nhds D hτ
    rw [glue_eq hAc ⟨h1.1.le, h1.2.le⟩ ⟨h1.1.le, h1.2.le⟩]
    exact (winProp_spec hAc k).init τ ⟨h1.1.le, h1.2.le⟩
  · intro τ hτ t ht
    obtain ⟨k, h1, h2⟩ := exists_win_nhds₂ D ht hτ
    have hτw : τ ∈ win D k := ⟨h2.1.le, h2.2.le⟩
    have htw : t ∈ win D k := ⟨h1.1.le, h1.2.le⟩
    have hw : HasDerivWithinAt (fun t' ↦ winProp hAc k t' τ)
        ((Acoef t).comp (winProp hAc k t τ)) (win D k) t :=
      (winProp_spec hAc k).eqn τ hτw t htw
    have hat : HasDerivAt (fun t' ↦ winProp hAc k t' τ) ((Acoef t).comp (winProp hAc k t τ)) t :=
      hw.hasDerivAt (Icc_mem_nhds h1.1 h1.2)
    have hev : (fun t' ↦ glue hAc t' τ) =ᶠ[𝓝 t] fun t' ↦ winProp hAc k t' τ :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds h1.1 h1.2) (fun t' ht' ↦ glue_eq hAc ht' hτw)
    rw [glue_eq hAc htw hτw]
    exact hat.congr_of_eventuallyEq hev
  · intro τ hτ u hu t ht
    obtain ⟨k1, h1, h2⟩ := exists_win_nhds₂ D ht hτ
    obtain ⟨k2, h3⟩ := exists_win_nhds D hu
    set k := max k1 k2
    have htw : t ∈ win D k := win_mono D (le_max_left _ _) ⟨h1.1.le, h1.2.le⟩
    have hτw : τ ∈ win D k := win_mono D (le_max_left _ _) ⟨h2.1.le, h2.2.le⟩
    have huw : u ∈ win D k := win_mono D (le_max_right _ _) ⟨h3.1.le, h3.2.le⟩
    rw [glue_eq hAc htw huw, glue_eq hAc huw hτw, glue_eq hAc htw hτw]
    exact BoussinesqBlowup.Layer.linPropagator_cocycle Acoef _ _ (hAc k) _ (winProp_spec hAc k) τ
        hτw u huw t htw

/-- Every smooth coefficient has a pre-propagator. -/
theorem exists_pre {D : Frame} {Acoef : ℝ → Mat2} (hA : ContDiffOn ℝ ∞ Acoef D.cdom) :
    ∃ R, PrePropagator D Acoef R := ⟨_, glue_pre hA⟩

end AffineCore.CascadeClasses.PrePropagator
