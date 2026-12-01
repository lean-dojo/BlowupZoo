/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.Evolution.MemberRuns.PostCrossing
import CAS.CEGA

/-!
# Members stay close through the over-tilt

Two members of the stage family stay close through the over-tilt phase (`members_close_overTilt`).
We also prove the facts on coordinates and slow time that this uses, and that a stage run
has not landed before its landing time (`notLandedBefore_of_isStageRun`).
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

/-- Two steering laws change only the first component of the tower field, so the field difference
has the size of the rate difference. -/
theorem G0_sub_eq_of_laws {g : RingGeom} (F : Frame g) (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (φ₁ φ₂ : SteeringLaw F) (cw : ℕ → ℝ → ℝ) (t : ℝ)
    (Z : ℝ → E F) (υ : ℝ → ℝ) :
    ‖G0 F Kop Pr κc ops φ₁ cw t Z υ - G0 F Kop Pr κc ops φ₂ cw t Z υ‖ =
      |rateMap F Kop Pr κc ops φ₁ Z υ t - rateMap F Kop Pr κc ops φ₂ Z υ t| := by
  have h : G0 F Kop Pr κc ops φ₁ cw t Z υ - G0 F Kop Pr κc ops φ₂ cw t Z υ =
      (rateMap F Kop Pr κc ops φ₁ Z υ t - rateMap F Kop Pr κc ops φ₂ Z υ t, 0) := by
    simp only [G0, Prod.mk_sub_mk, sub_self]
  rw [h, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]

/-- Lipschitz step of `members_close_overTilt`: along an admissible path, the rates of two steering
laws whose difference is controlled by `δ` differ by at most `Λ δ`. -/
private theorem members_close_overTilt_aux_rateLawLip {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Lφ Mφ : ℝ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (φ₁ φ₂ : SteeringLaw F), LawReg F φ₁ T R γ c r₀ Lφ Mφ →
    LawReg F φ₂ T R γ c r₀ Lφ Mφ →
      ∀ δ : ℝ, (∀ t ∈ Icc 0 T, ∀ z ∈ Region F R γ c r₀, ∀ J D : Fin (F.k + 1) → (R2 →L[ℝ] R2),
        |φ₁ t z J D - φ₂ t z J D| ≤ δ) →
      ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      υh t₀ = rateMap F Kop Pr κc ops φ₁ h υh t₀ → υh t₀ = rateMap F Kop Pr κc ops φ₂ h υh t₀ →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
        ∀ s ∈ Icc 0 T', |rateOf F Kop Pr κc ops φ₁ t₀ υh Z s -
          rateOf F Kop Pr κc ops φ₂ t₀ υh Z s| ≤ Λ * δ := by
  classical
  set Mυ : ℝ := max Mφ |R|
  have hMυ0 : 0 ≤ Mυ := le_max_of_le_right (abs_nonneg _)
  obtain ⟨Λ₁, hΛ₁0, hΛ₁⟩ := tower_layers_lip F Kop Pr κc ops hK T R γ c r₀ hF (3 * Mυ)
  obtain ⟨Cv, hCv0, hCv⟩ := tower_J_vlip F Kop Pr κc ops hK T R γ c r₀ hF (3 * Mυ)
  set Lp : ℝ := max Lφ 0
  have hLp0 : 0 ≤ Lp := le_max_right _ _
  have hLφLp : Lφ ≤ Lp := le_max_left _ _
  set Kv : ℝ := 2 * Lp * Cv with hKvdef
  have hKv0 : 0 ≤ Kv := by positivity
  set dl : ℝ := 1 / (2 * Kv + 2) with hdldef
  have hdl0 : 0 < dl := by rw [hdldef]; positivity
  have hKdl : Kv * dl ≤ 1 / 2 := by grind
  set α : ℝ := 2 with hα
  set β : ℝ := 2 + 4 * Lp * Λ₁ with hβ
  have hα0 : (0 : ℝ) ≤ α := by rw [hα]; norm_num
  have hβ1 : 1 ≤ β := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max T 0 ≤ N * dl := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max T 0 / dl)
    exact ⟨N, by rwa [div_le_iff₀ hdl0] at hN⟩
  set e : ℕ → ℝ := fun j ↦ α * j * β ^ j
  have he0 : ∀ j, 0 ≤ e j := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).1
  have hemono : ∀ j, e j ≤ e (j + 1) := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).2.1
  have hestep : ∀ j, β * e j + α ≤ e (j + 1) := fun j ↦ (rate_lip_aux_seq α β hα0 hβ1 j).2.2
  refine ⟨e N, he0 N, ?_⟩
  intro φ₁ φ₂ hφ₁ hφ₂ δ hδ t₀ T' h Z υh ht₀ hT' hT hh hhR hH hc1 hc2 hZ
  have hδ0 : 0 ≤ δ :=
    (abs_nonneg _).trans (hδ t₀ ⟨ht₀, hT'.trans hT⟩ (h t₀) (hhR t₀ ⟨ht₀, le_rfl⟩)
        (fun _ ↦ 0) (fun _ ↦ 0))
  obtain ⟨hυc, hυh, hυfix⟩ :=
    rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ₁ hφ₁ t₀ T' h Z υh ht₀ hT' hT hh hhR hH hc1 hZ
  obtain ⟨hυc', hυh', hυfix'⟩ :=
    rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ₂ hφ₂ t₀ T' h Z υh ht₀ hT' hT hh hhR hH hc2 hZ
  set υ := rateOf F Kop Pr κc ops φ₁ t₀ υh Z
  set υ' := rateOf F Kop Pr κc ops φ₂ t₀ υh Z
  have hbdυ : ∀ (φ : SteeringLaw F) (w : ℝ → ℝ), LawReg F φ T R γ c r₀ Lφ Mφ →
      (∀ r ∈ Icc 0 t₀, w r = υh r) →
      (∀ r ∈ Icc t₀ T', w r = rateMap F Kop Pr κc ops φ Z w r) → ∀ r ∈ Icc 0 T', |w r| ≤ Mυ := by
    intro φ w hφ hwh hwf r hr
    by_cases hrt : r ≤ t₀
    · rw [hwh r ⟨hr.1, hrt⟩]; exact (hH.rate_bd r ⟨hr.1, hrt⟩).trans
          ((le_abs_self R).trans (le_max_right _ _))
    · have hr' : r ∈ Icc t₀ T' := ⟨le_of_not_ge hrt, hr.2⟩
      rw [hwf r hr']
      exact (hφ.bound r ⟨ht₀.trans hr'.1, hr'.2.trans hT⟩ (Z r) (hZ.mem r hr') _ _).trans
          (le_max_left _ _)
  have hυb : ∀ r ∈ Icc 0 T', |υ r| ≤ Mυ := hbdυ φ₁ υ hφ₁ hυh hυfix
  have hυb' : ∀ r ∈ Icc 0 T', |υ' r| ≤ Mυ := hbdυ φ₂ υ' hφ₂ hυh' hυfix'
  have hυb3 : ∀ r ∈ Icc 0 T', |υ r| ≤ 3 * Mυ := fun r hr ↦ (hυb r hr).trans (by linarith)
  have hυb3' : ∀ r ∈ Icc 0 T', |υ' r| ≤ 3 * Mυ := fun r hr ↦ (hυb' r hr).trans (by linarith)
  set sj : ℕ → ℝ := fun j ↦ min T' (t₀ + j * dl) with hsj
  have hsj0 : sj 0 = t₀ := by simp [hsj, hT']
  have hsj_mem : ∀ j, sj j ∈ Icc t₀ T' :=
    fun j ↦ ⟨le_min hT' (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  have hsj_step : ∀ j, sj j ≤ sj (j + 1) ∧ sj (j + 1) - sj j ≤ dl := by
    intro j
    have eq1 : t₀ + ((j + 1 : ℕ) : ℝ) * dl = (t₀ + j * dl) + dl := by push_cast; ring
    simp only [hsj]; rw [eq1]
    constructor
    · exact min_le_min le_rfl (by linarith)
    · rcases le_total T' (t₀ + j * dl) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h1]
        have := min_le_right T' (t₀ + ↑j * dl + dl); linarith
  have hsN : sj N = T' := by
    refine min_eq_left ?_
    have : T' - t₀ ≤ max T 0 := by have := le_max_left T 0; linarith
    linarith
  have hQ : ∀ j : ℕ, ∀ r ∈ Icc 0 (sj j), |υ r - υ' r| ≤ e j * δ := by
    intro j
    induction j with
    | zero =>
      intro r hr; rw [hsj0] at hr
      rw [hυh r hr, hυh' r hr, sub_self, abs_zero]; positivity
    | succ j ih =>
      set a := sj j
      set b := sj (j + 1)
      have hab : a ≤ b := (hsj_step j).1
      have hba : b - a ≤ dl := (hsj_step j).2
      have ham : a ∈ Icc t₀ T' := hsj_mem j
      have hbm : b ∈ Icc t₀ T' := hsj_mem (j + 1)
      set w : ℝ → ℝ := fun r ↦ υ (min r a) + (υ' (max r a) - υ' a) with hw
      have hw_le : ∀ r ≤ a, w r = υ r := fun r hr ↦ by
        simp only [hw, min_eq_left hr, max_eq_right hr, sub_self, add_zero]
      have hw_ge : ∀ r, a ≤ r → w r = υ a + (υ' r - υ' a) := fun r hr ↦ by
        simp only [hw, min_eq_right hr, max_eq_left hr]
      have hwc : ContinuousOn w (Icc 0 T') := by
        refine ContinuousOn.add ?_ (ContinuousOn.sub ?_ continuousOn_const)
        · exact hυc.comp (continuous_id.min continuous_const).continuousOn (fun r hr ↦
              ⟨le_min hr.1 (ht₀.trans ham.1), (min_le_right _ _).trans ham.2⟩)
        · exact hυc'.comp (continuous_id.max continuous_const).continuousOn (fun r hr ↦
              ⟨hr.1.trans (le_max_left _ _), max_le hr.2 ham.2⟩)
      have hwh : ∀ r ∈ Icc 0 t₀, w r = υh r := fun r hr ↦ by
        rw [hw_le r (hr.2.trans ham.1)]; exact hυh r hr
      have hwb : ∀ r ∈ Icc 0 T', |w r| ≤ 3 * Mυ := by
        intro r hr
        by_cases hra : r ≤ a
        · rw [hw_le r hra]; exact hυb3 r hr
        · rw [hw_ge r (le_of_not_ge hra)]
          have h1 := hυb a ⟨ht₀.trans ham.1, ham.2⟩; have h2 := hυb' r hr; have h3 :=
            hυb' a ⟨ht₀.trans ham.1, ham.2⟩
          have := abs_add_le (υ a) (υ' r - υ' a); have := abs_sub (υ' r) (υ' a)
          linarith
      have hwυ' : ∀ r ∈ Icc 0 T', |w r - υ' r| ≤ e j * δ := by
        intro r hr
        by_cases hra : r ≤ a
        · rw [hw_le r hra]; exact ih r ⟨hr.1, hra⟩
        · rw [hw_ge r (le_of_not_ge hra), show υ a + (υ' r - υ' a) - υ' r = υ a - υ' a by ring]
          exact ih a ⟨ht₀.trans ham.1, le_rfl⟩
      have hI : Icc a b ⊆ Icc 0 T' := Icc_subset_Icc (ht₀.trans ham.1) hbm.2
      have hdc : ContinuousOn (fun r ↦ |υ r - υ' r|) (Icc a b) :=
        ((hυc.mono hI).sub (hυc'.mono hI)).abs
      obtain ⟨rm, hrm, hmax⟩ :=
        (isCompact_Icc : IsCompact (Icc a b)).exists_isMaxOn ⟨a, left_mem_Icc.2 hab⟩ hdc
      set D := |υ rm - υ' rm| with hD
      have hDle : ∀ r ∈ Icc a b, |υ r - υ' r| ≤ D := fun r hr ↦ hmax hr
      have hrm_t : rm ∈ Icc t₀ T' := ⟨ham.1.trans hrm.1, hrm.2.trans hbm.2⟩
      have hejδ : 0 ≤ e j * δ := mul_nonneg (he0 j) hδ0
      have hV : |rateMap F Kop Pr κc ops φ₁ Z υ rm - rateMap F Kop Pr κc ops φ₁ Z w rm| ≤
          Kv * (rm - a) * (D + e j * δ) := by
        have hgr := hCv t₀ T' h Z υh υ w ht₀ hT' hT hh hhR hH hZ hυc hwc hυh hwh hυb3 hwb a ham
          (fun r hr ↦ (hw_le r hr.2).symm) rm ⟨hrm.1, hrm_t.2⟩ (D + e j * δ)
          (fun r hr ↦ by
            rw [hw_ge r hr.1, show υ r - (υ a + (υ' r - υ' a)) =
                (υ r - υ' r) - (υ a - υ' a) by ring]
            refine (abs_sub _ _).trans
                (add_le_add (hDle r ⟨hr.1, hr.2.trans hrm.2⟩) (ih a ⟨ht₀.trans ham.1, le_rfl⟩)))
        have hJ : ‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ ≤
            Cv * (rm - a) * (D + e j * δ) :=
          (pi_norm_le_iff_of_nonneg (by have := hrm.1; positivity)).2 fun i ↦ by
            rw [Pi.sub_apply]; exact (hgr i).1
        have hDg : ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖ ≤
            Cv * (rm - a) * (D + e j * δ) :=
          (pi_norm_le_iff_of_nonneg (by have := hrm.1; positivity)).2 fun i ↦ by
            rw [Pi.sub_apply]; exact (hgr i).2
        have hz := hZ.mem rm hrm_t
        have hl := hφ₁.lip rm ⟨ht₀.trans hrm_t.1, hrm_t.2.trans hT⟩ (Z rm) hz (Z rm) hz
            (siteGrads F Kop Pr κc ops Z υ rm)
          (siteGrads F Kop Pr κc ops Z w rm) (nodeGrads F Kop Pr κc ops Z υ rm)
            (nodeGrads F Kop Pr κc ops Z w rm)
        rw [sub_self, norm_zero, zero_add] at hl
        refine hl.trans ?_
        have hX : 0 ≤ ‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖ := by positivity
        calc Lφ * (‖siteGrads F Kop Pr κc ops Z υ rm - siteGrads F Kop Pr κc ops Z w rm‖ +
              ‖nodeGrads F Kop Pr κc ops Z υ rm - nodeGrads F Kop Pr κc ops Z w rm‖)
            ≤ Lp * (Cv * (rm - a) * (D + e j * δ) + Cv * (rm - a) * (D + e j * δ)) :=
              (mul_le_mul_of_nonneg_right hLφLp hX).trans
                (mul_le_mul_of_nonneg_left (add_le_add hJ hDg) hLp0)
          _ = Kv * (rm - a) * (D + e j * δ) := by rw [hKvdef]; ring
      have hL : |rateMap F Kop Pr κc ops φ₁ Z w rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm| ≤
          Lp * (2 * (Λ₁ * (e j * δ))) + δ := by
        obtain ⟨-, -, -, hJ, hDg⟩ :=
          hΛ₁ t₀ T' h Z Z υh w υ' ht₀ hT' hT hh hhR hH hZ hZ hwc hυc' hwh hυh' hwb hυb3' rm
              hrm_t 0 (e j * δ)
          (fun r _ ↦ by rw [sub_self, norm_zero]) (fun r hr ↦
            hwυ' r ⟨ht₀.trans hr.1, hr.2.trans hrm_t.2⟩)
        rw [zero_add] at hJ hDg
        have hJn : ‖siteGrads F Kop Pr κc ops Z w rm - siteGrads F Kop Pr κc ops Z υ' rm‖ ≤
            Λ₁ * (e j * δ) :=
          (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by rw [Pi.sub_apply]; exact hJ i
        have hDn : ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops Z υ' rm‖ ≤
            Λ₁ * (e j * δ) :=
          (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by rw [Pi.sub_apply]; exact hDg i
        have hz := hZ.mem rm hrm_t
        have htT0 : rm ∈ Icc 0 T := ⟨ht₀.trans hrm_t.1, hrm_t.2.trans hT⟩
        have hl := hφ₁.lip rm htT0 (Z rm) hz (Z rm) hz (siteGrads F Kop Pr κc ops Z w rm)
          (siteGrads F Kop Pr κc ops Z υ' rm) (nodeGrads F Kop Pr κc ops Z w rm)
            (nodeGrads F Kop Pr κc ops Z υ' rm)
        rw [sub_self, norm_zero, zero_add] at hl
        have hlaw := hδ rm htT0 (Z rm) hz (siteGrads F Kop Pr κc ops Z υ' rm)
            (nodeGrads F Kop Pr κc ops Z υ' rm)
        have e1 : rateMap F Kop Pr κc ops φ₁ Z w rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm =
            (φ₁ rm (Z rm) (siteGrads F Kop Pr κc ops Z w rm) (nodeGrads F Kop Pr κc ops Z w rm) -
              φ₁ rm (Z rm) (siteGrads F Kop Pr κc ops Z υ' rm)
                (nodeGrads F Kop Pr κc ops Z υ' rm)) +
            (φ₁ rm (Z rm) (siteGrads F Kop Pr κc ops Z υ' rm) (nodeGrads F Kop Pr κc ops Z υ' rm) -
              φ₂ rm (Z rm) (siteGrads F Kop Pr κc ops Z υ' rm)
                (nodeGrads F Kop Pr κc ops Z υ' rm)) := by
          unfold rateMap; ring
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add (hl.trans ?_) hlaw)
        have hX : 0 ≤ ‖siteGrads F Kop Pr κc ops Z w rm - siteGrads F Kop Pr κc ops Z υ' rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops Z υ' rm‖ := by positivity
        have hsum : ‖siteGrads F Kop Pr κc ops Z w rm - siteGrads F Kop Pr κc ops Z υ' rm‖ +
            ‖nodeGrads F Kop Pr κc ops Z w rm - nodeGrads F Kop Pr κc ops Z υ' rm‖ ≤
              2 * (Λ₁ * (e j * δ)) := by linarith
        exact (mul_le_mul_of_nonneg_right hLφLp hX).trans (mul_le_mul_of_nonneg_left hsum hLp0)
      have hDeq : D = |rateMap F Kop Pr κc ops φ₁ Z υ rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm| := by
        cas
      have hDb : D ≤ Kv * (rm - a) * (D + e j * δ) + (Lp * (2 * (Λ₁ * (e j * δ))) + δ) := by
        have e1 : rateMap F Kop Pr κc ops φ₁ Z υ rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm =
            (rateMap F Kop Pr κc ops φ₁ Z υ rm - rateMap F Kop Pr κc ops φ₁ Z w rm) +
              (rateMap F Kop Pr κc ops φ₁ Z w rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm) := by ring
        have h3 : |rateMap F Kop Pr κc ops φ₁ Z υ rm - rateMap F Kop Pr κc ops φ₂ Z υ' rm| ≤
            Kv * (rm - a) * (D + e j * δ) + (Lp * (2 * (Λ₁ * (e j * δ))) + δ) := by
          rw [e1]; exact (abs_add_le _ _).trans (add_le_add hV hL)
        calc D = _ := hDeq
          _ ≤ _ := h3
      have hKr : Kv * (rm - a) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (by linarith [hrm.2]) hKv0).trans hKdl
      have hDfin : D ≤ (1 + 4 * Lp * Λ₁) * (e j * δ) + α * δ := by
        have h1 : Kv * (rm - a) * (D + e j * δ) ≤ 1 / 2 * (D + e j * δ) :=
          mul_le_mul_of_nonneg_right hKr (by positivity)
        rw [hα]; linarith [hDb, h1]
      have hstep : (1 + 4 * Lp * Λ₁) * (e j * δ) + α * δ ≤ e (j + 1) * δ := by
        have h2 : (1 + 4 * Lp * Λ₁) * (e j * δ) ≤ β * (e j * δ) :=
          mul_le_mul_of_nonneg_right (by rw [hβ]; linarith) hejδ
        calc (1 + 4 * Lp * Λ₁) * (e j * δ) + α * δ ≤ β * (e j * δ) + α * δ := by linarith
          _ = (β * e j + α) * δ := by ring
          _ ≤ e (j + 1) * δ := mul_le_mul_of_nonneg_right (hestep j) hδ0
      intro r hr
      by_cases hra : r ≤ a
      · exact (ih r ⟨hr.1, hra⟩).trans (mul_le_mul_of_nonneg_right (hemono j) hδ0)
      · exact (hDle r ⟨le_of_not_ge hra, hr.2⟩).trans (hDfin.trans hstep)
  intro s hs
  exact hQ N s (by rw [hsN]; exact hs)

/-- `|n / max d (1/2) - n' / max d' (1/2)| ≤ 4 (|n - n'| (|d'| + 1/2) + |n'| |d - d'|)`. -/
private theorem members_close_overTilt_aux_frac (n n' d d' : ℝ) :
    |n / max d (1 / 2) - n' / max d' (1 / 2)| ≤
        4 * (|n - n'| * (|d'| + 1 / 2) + |n'| * |d - d'|) := by
  have h1 : (1 : ℝ) / 2 ≤ max d (1 / 2) := le_max_right _ _
  have h2 : (1 : ℝ) / 2 ≤ max d' (1 / 2) := le_max_right _ _
  have hp1 : 0 < max d (1 / 2) := by linarith
  have hp2 : 0 < max d' (1 / 2) := by linarith
  have e1 : n / max d (1 / 2) - n' / max d' (1 / 2) =
      ((n - n') * max d' (1 / 2) + n' * (max d' (1 / 2) - max d (1 / 2))) /
      (max d (1 / 2) * max d' (1 / 2)) := by
    grind
  rw [e1, abs_div, abs_of_pos (mul_pos hp1 hp2)]
  rw [div_le_iff₀ (mul_pos hp1 hp2)]
  have hA : |(n - n') * max d' (1 / 2) + n' * (max d' (1 / 2) - max d (1 / 2))| ≤
      |n - n'| * (|d'| + 1 / 2) + |n'| * |d - d'| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_pos hp2]
      exact max_le ((le_abs_self _).trans (by linarith [abs_nonneg d']))
          (by linarith [abs_nonneg d'])
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_sub_comm]; exact abs_max_sub_max_le_abs _ _ _
  have hB : 0 ≤ |n - n'| * (|d'| + 1 / 2) + |n'| * |d - d'| := by positivity
  have hprod : 1 / 4 ≤ max d (1 / 2) * max d' (1 / 2) := by nlinarith
  nlinarith

/-- The over-tilt law `lawV` for two members that differ only in the over-tilt length `D` differs by
an explicit multiple of `|D - D'|`. -/
private theorem members_close_overTilt_aux_lawV_sub {g : RingGeom} (F : Frame g) (pd : PhaseData)
    (RJ D' : ℝ) (t : ℝ) (z : E F)
    (J D : Fin (F.k + 1) → (R2 →L[ℝ] R2)) {Φ Ψ Mw Bs BP Bc KΔ : ℝ}
    (hϖ : |pd.varpi| ≤ Φ) (hψ : |pd.psi0| ≤ Ψ) (hW : |aW F RJ z D| ≤ Mw) (hσ : |sigW F z| ≤ Bs)
    (hPu : |Evolution.Tower.dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)| ≤ BP)
    (hPu' : |Evolution.Tower.dPu { pd with D := D' } (pd.varpi * (t - pd.tCross))
      (clampC F pd z)| ≤ BP)
    (hPC' : |Evolution.Tower.dPC { pd with D := D' } (pd.varpi * (t - pd.tCross))
      (clampC F pd z)| ≤ BP)
    (hC0 : |Cdot0 F pd.psi0 pd.levFloor z (clampGr F RJ D)| ≤ Bc)
    (hC1 : |Cdot1 F pd.psi0 pd.levFloor z| ≤ Bc)
    (hdu : |Evolution.Tower.dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
      Evolution.Tower.dPu { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)| ≤ KΔ)
    (hdC : |Evolution.Tower.dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z) -
      Evolution.Tower.dPC { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)| ≤ KΔ) :
    |lawV F pd RJ t z J D - lawV F { pd with D := D' } RJ t z J D| ≤
      4 * ((Φ * Ψ + Ψ * Bc) * KΔ * (Bs + Ψ * BP * Bc + 1 / 2) +
        (Mw + Φ * Ψ * BP + Ψ * BP * Bc) * (Ψ * Bc * KΔ)) := by
  have hΦ0 : 0 ≤ Φ := (abs_nonneg _).trans hϖ
  have hΨ0 : 0 ≤ Ψ := (abs_nonneg _).trans hψ
  have hBP0 : 0 ≤ BP := (abs_nonneg _).trans hPu
  have hBc0 : 0 ≤ Bc := (abs_nonneg _).trans hC1
  have hK0 : 0 ≤ KΔ := (abs_nonneg _).trans hdu
  have hMw0 : 0 ≤ Mw := (abs_nonneg _).trans hW
  set W := aW F RJ z D
  set σ := sigW F z
  set Pu := Evolution.Tower.dPu pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)
  set PC := Evolution.Tower.dPC pd (pd.varpi * (t - pd.tCross)) (clampC F pd z)
  set Pu' := Evolution.Tower.dPu { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)
  set PC' := Evolution.Tower.dPC { pd with D := D' } (pd.varpi * (t - pd.tCross)) (clampC F pd z)
  set C0 := Cdot0 F pd.psi0 pd.levFloor z (clampGr F RJ D)
  set C1 := Cdot1 F pd.psi0 pd.levFloor z
  have e1 : lawV F pd RJ t z J D = (W + pd.varpi * pd.psi0 * Pu + pd.psi0 * PC * C0) /
      max (σ - pd.psi0 * PC * C1) (1 / 2) := rfl
  have e2 : lawV F { pd with D := D' } RJ t z J D =
      (W + pd.varpi * pd.psi0 * Pu' + pd.psi0 * PC' * C0) /
      max (σ - pd.psi0 * PC' * C1) (1 / 2) := rfl
  rw [e1, e2]
  refine (members_close_overTilt_aux_frac _ _ _ _).trans ?_
  have hn : |W + pd.varpi * pd.psi0 * Pu + pd.psi0 * PC * C0 -
      (W + pd.varpi * pd.psi0 * Pu' + pd.psi0 * PC' * C0)| ≤ (Φ * Ψ + Ψ * Bc) * KΔ := by
    have e : W + pd.varpi * pd.psi0 * Pu + pd.psi0 * PC * C0 -
        (W + pd.varpi * pd.psi0 * Pu' + pd.psi0 * PC' * C0) =
        pd.varpi * pd.psi0 * (Pu - Pu') + pd.psi0 * C0 * (PC - PC') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) hΦ0) hdu
        (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul hψ hC0 (abs_nonneg _) hΨ0) hdC (abs_nonneg _) (by positivity))
  have hd' : |σ - pd.psi0 * PC' * C1| ≤ Bs + Ψ * BP * Bc := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add hσ (mul_le_mul (mul_le_mul hψ hPC' (abs_nonneg _) hΨ0) hC1
        (abs_nonneg _) (by positivity))
  have hn' : |W + pd.varpi * pd.psi0 * Pu' + pd.psi0 * PC' * C0| ≤
      Mw + Φ * Ψ * BP + Ψ * BP * Bc := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hW ?_)) ?_)
    · rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hϖ hψ (abs_nonneg _) hΦ0) hPu'
          (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hψ hPC' (abs_nonneg _) hΨ0) hC0
          (abs_nonneg _) (by positivity)
  have hdd : |σ - pd.psi0 * PC * C1 - (σ - pd.psi0 * PC' * C1)| ≤ Ψ * Bc * KΔ := by
    have e : σ - pd.psi0 * PC * C1 - (σ - pd.psi0 * PC' * C1) =
        -(pd.psi0 * C1 * (PC - PC')) := by ring
    rw [e, abs_neg, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hψ hC1 (abs_nonneg _) hΨ0) hdC (abs_nonneg _) (by positivity)
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h4
  · exact mul_le_mul hn (by linarith) (by positivity) (by positivity)
  · exact mul_le_mul hn' hdd (abs_nonneg _) (by positivity)

/-- The constants of the tower field along two admissible paths: the weighted velocity at the
centre, the site gradients and the node gradients move by at most `Λ₁ (C + C')`. -/
private theorem members_close_overTilt_aux_towerConsts {g : RingGeom} (F : Frame g)
    (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ)
    (ops : RingRecipeOps g Pr κc) (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) (Mυ : ℝ) :
    ∃ (Rb Λ₁ : ℝ) (Cs Lc Ct : Fin (F.k + 1) → ℝ) (Sσ CsS LcS CtS : ℝ), 0 ≤ Rb ∧ 0 ≤ Λ₁ ∧
    Sσ = Real.sqrt (|κc| * |R|) ∧ 0 ≤ CsS ∧ 0 ≤ LcS ∧ 0 ≤ CtS ∧
      (∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      ContinuousOn υ (Icc 0 T') → (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) →
      (∀ i : Fin (F.k + 1),
        RegDataR Pr (F.P (i.val + 1)) κc (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) T' Rb
          (γL F r₀ i ^ 2) c (r₀ i)) ∧
      (∀ n, n ≤ F.k + 1 →
        ContinuousOn (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n)) (Icc t₀ T') ∧
        ∀ t ∈ Icc t₀ T', ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t‖ ≤ Rb) ∧
      (∀ cw : ℕ → ℝ → ℝ, CentreWeightOK cw →
        ContinuousOn (fun t ↦ UltAtW F cw Z υ (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) (Icc t₀ T') ∧
        ∀ t ∈ Icc t₀ T', ‖UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t
          (xcOf F Z t)‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T', ‖siteGrads F Kop Pr κc ops Z υ t i‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ContinuousOn (fun t ↦ siteGrads F Kop Pr κc ops Z υ t i) (Icc t₀ T')) ∧
      (∀ i : Fin (F.k + 1), ∀ t ∈ Icc t₀ T', ‖nodeGrads F Kop Pr κc ops Z υ t i‖ ≤ Rb) ∧
      (∀ i : Fin (F.k + 1), ContinuousOn (fun t ↦ nodeGrads F Kop Pr κc ops Z υ t i) (Icc t₀ T')) ∧
      (∀ i : Fin (F.k + 1),
        (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.Aflat =
          (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat)) ∧
      (∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh υ υ' : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ContinuousOn υ (Icc 0 T') → ContinuousOn υ' (Icc 0 T') →
      (∀ s ∈ Icc 0 t₀, υ s = υh s) → (∀ s ∈ Icc 0 t₀, υ' s = υh s) →
      (∀ s ∈ Icc 0 T', |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 T', |υ' s| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', ∀ C C' : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
      (∀ s ∈ Icc t₀ t, |υ s - υ' s| ≤ C') →
        (∀ i : Fin (F.k + 1),
          DataCloseR (bg F Kop Pr κc ops Z υ (i.val + 1)) (bg F Kop Pr κc ops W υ' (i.val + 1))
            (kinOf F Z i) (kinOf F W i) t
            (Λ₁ * (C + C'))) ∧
        (∀ n, n ≤ F.k + 1 →
          ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) t -
              nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) t‖ ≤ Λ₁ * (C + C')) ∧
        (∀ cw : ℕ → ℝ → ℝ, CentreWeightOK cw →
          ‖UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t) -
              UltAtW F cw W υ' (F.k + 2) (fieldsUpTo F Kop Pr κc ops W υ' (F.k + 2)) t
                (xcOf F W t)‖ ≤ Λ₁ * (C + C')) ∧
        (∀ i : Fin (F.k + 1), ‖siteGrads F Kop Pr κc ops Z υ t i -
          siteGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ₁ * (C + C')) ∧
        ∀ i : Fin (F.k + 1), ‖nodeGrads F Kop Pr κc ops Z υ t i -
          nodeGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ₁ * (C + C')) ∧
      (∀ i, 0 ≤ Cs i) ∧ (∀ i, 0 ≤ Lc i) ∧ (∀ i, 0 ≤ Ct i) ∧ (∀ i, Cs i ≤ CsS) ∧ (∀ i, Lc i ≤ LcS) ∧
      (∀ i, Ct i ≤ CtS) ∧
      (∀ i : Fin (F.k + 1), ∀ (B : BgR g) (D : Evolution.KinData (F.P (i.val + 1)).M) (τ : ℝ),
        τ - B.tIn ≤
        T → RegDataR Pr (F.P (i.val + 1)) κc B D τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      ContinuousOn (ops.ad (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ContinuousOn (ops.bd (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm 0 (ops.Gam (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤
        ENNReal.ofReal (Cs i) ∧
        Analysis.cnorm 0 (ops.om (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤ ENNReal.ofReal (Cs i) ∧
        |ops.ad (F.P (i.val + 1)) B D t| ≤ Cs i ∧ |ops.bd (F.P (i.val + 1)) B D t| ≤ Cs i) ∧
      (∀ i : Fin (F.k + 1),
            ∀ (B₁ B₂ : BgR g) (D₁ D₂ : Evolution.KinData (F.P (i.val + 1)).M) (τ : ℝ),
        τ - B₁.tIn ≤ T → B₁.tIn = B₂.tIn →
      B₁.Aflat = B₂.Aflat → RegDataR Pr (F.P (i.val + 1)) κc B₁ D₁ τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      RegDataR Pr (F.P (i.val + 1)) κc B₂ D₂ τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      ∀ δ : ℝ, 0 ≤ δ → DataCloseR B₁ B₂ D₁ D₂ τ δ → ∀ t ∈ Icc B₁.tIn τ,
        Analysis.cnorm 0 (fun x ↦ ops.Gam (F.P (i.val + 1)) B₁ D₁ (F.Nof i.val) t x -
          ops.Gam (F.P (i.val + 1)) B₂ D₂ (F.Nof i.val) t x) ≤ ENNReal.ofReal (Lc i * δ) ∧
        Analysis.cnorm 0 (fun x ↦ ops.om (F.P (i.val + 1)) B₁ D₁ (F.Nof i.val) t x -
          ops.om (F.P (i.val + 1)) B₂ D₂ (F.Nof i.val) t x) ≤ ENNReal.ofReal (Lc i * δ) ∧
        |ops.ad (F.P (i.val + 1)) B₁ D₁ t - ops.ad (F.P (i.val + 1)) B₂ D₂ t| ≤ Lc i * δ ∧
            |ops.bd (F.P (i.val + 1)) B₁ D₁ t - ops.bd (F.P (i.val + 1)) B₂ D₂ t| ≤ Lc i * δ) ∧
      (∀ i : Fin (F.k + 1),
            ∀ (u₁ u₂ : ℝ → R2 → R2) (t : ℝ) (G₁ G₂ : Analysis.Poly (F.P (i.val + 1)).M) (J dJ : ℝ),
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
            |Analysis.truncJet (F.P (i.val + 1)).M (u₁ t) m p q| ≤ J) →
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
            |Analysis.truncJet (F.P (i.val + 1)).M (u₂ t) m p q| ≤ J) →
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.truncJet (F.P (i.val + 1)).M (u₁ t) m p q -
            Analysis.truncJet (F.P (i.val + 1)).M (u₂ t) m p q| ≤ dJ) →
      ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₁ t G₁ -
            Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₂ t G₂‖ ≤
            Ct i * (J * ‖G₁ - G₂‖ + ‖G₂‖ * dJ) ∧
        ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₁ t G₁‖ ≤
            Ct i * J * ‖G₁‖) := by
  obtain ⟨Rb, hRb0, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  obtain ⟨Λ₁, hΛ₁0, hΛ₁⟩ := tower_layers_lip F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  have hCs' : ∀ i : Fin (F.k + 1), ∃ C : ℝ, 0 ≤ C ∧ _ :=
    fun i ↦ ops.size (F.P (i.val + 1)) (F.Nof i.val) T Rb (γL F r₀ i ^ 2) c (r₀ i) 0
  choose Cs hCs0 hCs using hCs'
  have hLc' : ∀ i : Fin (F.k + 1), ∃ Lc : ℝ, 0 ≤ Lc ∧ _ :=
    fun i ↦ ops.lip (F.P (i.val + 1)) (F.Nof i.val) T Rb (γL F r₀ i ^ 2) c (r₀ i) 0
  choose Lc hLc0 hLc using hLc'
  have hCt' : ∀ i : Fin (F.k + 1), ∃ C : ℝ, 0 ≤ C ∧ _ :=
    fun i ↦ Evolution.truncField_sub_le (F.P (i.val + 1)).M (F.P (i.val + 1)).M
  choose Ct hCt0 hCt using hCt'
  refine ⟨Rb, Λ₁, Cs, Lc, Ct, Real.sqrt (|κc| * |R|), ∑ i, Cs i, ∑ i, Lc i, ∑ i, Ct i,
      hRb0, hΛ₁0, rfl,
    Finset.sum_nonneg fun i _ ↦ hCs0 i, Finset.sum_nonneg fun i _ ↦
      hLc0 i, Finset.sum_nonneg fun i _ ↦ hCt0 i, hRb, hΛ₁,
    hCs0, hLc0, hCt0, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hCs, hLc, hCt⟩
  · exact Finset.single_le_sum (f := fun i ↦ Cs i) (fun i _ ↦ hCs0 i) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun i ↦ Lc i) (fun i _ ↦ hLc0 i) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun i ↦ Ct i) (fun i _ ↦ hCt0 i) (Finset.mem_univ i)

set_option maxHeartbeats 1000000 in
-- 416814 heartbeats: 14 `linarith`, 6 `omega`, 4 `simp`; 371-line proof, 47-line statement
/-- Two members of the stage family with over-tilt lengths `D₁` and `D₂` that cross at the same slow
time and slope stay within `K |D₁ - D₂|` of each other through the over-tilt, and each history is
`M`-Lipschitz there. -/
theorem members_close_overTilt {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (Cg Cr Cε En : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (b : Tower.RingBaseParams g)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀))
    (k : ℕ) (pn : LayerParams) (Γ : StepConsts k) :
    ∃ K M : ℝ, 0 ≤ K ∧ 0 ≤ M ∧
    ∀ (T₁ T₂ : Tower.TowerData g κc Pr) (c₁ c₂ : Tower.ControlMember Tower.flatScheme)
    (t₁ t₂ sv σv : ℝ),
      (∀ m, m ≤ k → ∀ t ∈ Icc 0 (min t₁ t₂), Tower.TowerData.cwt T₁ m t =
        Tower.TowerData.cwt T₂ m t) →
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₁ k c₁ pn.β pn.Λ pn.aPrev
        t₁ → T₁.BaseOKRing Cg b → StepFactsCore Kop χ₀ hχ T T₁ b k pn c₁ t₁ Γ →
      (1 ≤ k → ∀ s ∈ Ico (T.pl.t k) t₁,
        Tower.StageRecords (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T T₁ k s) →
      (∀ s ∈ Ioo (T.pl.t k) t₁, (T₁.nbg (k + 1) s).WellFormed ∧ (1 ≤ k → (T₁.nbg k s).WellFormed)) →
      (∀ t ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
        ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) t i‖ < Γ.RJ) →
      (∀ sv' σv' : ℝ, Crossed T₁ k sv' → CrossSlope T₁ k sv' σv' → T₁.pl.ofSlow k sv' ≤ t₁ →
        ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (phaseDataOf T₁ k sv' σv' c₁.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
          (historyOf T T₁ b k pn Γ.box.Tera) (rateHist T₁) (T₁.pl.ofSlow k sv') t₁) →
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T₂ k c₂ pn.β pn.Λ pn.aPrev
        t₂ → T₂.BaseOKRing Cg b → StepFactsCore Kop χ₀ hχ T T₂ b k pn c₂ t₂ Γ →
      (1 ≤ k → ∀ s ∈ Ico (T.pl.t k) t₂,
        Tower.StageRecords (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Cr Cε En T T₂ k s) →
      (∀ s ∈ Ioo (T.pl.t k) t₂, (T₂.nbg (k + 1) s).WellFormed ∧ (1 ≤ k → (T₂.nbg k s).WellFormed)) →
      (∀ t ∈ Icc (T.pl.t k) t₂, ∀ i : Fin (k + 1),
        ‖nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) t i‖ < Γ.RJ) →
      (∀ sv' σv' : ℝ, Crossed T₂ k sv' → CrossSlope T₂ k sv' σv' → T₂.pl.ofSlow k sv' ≤ t₂ →
        ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (phaseDataOf T₂ k sv' σv' c₂.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor) Γ.RJ
          (historyOf T T₂ b k pn Γ.box.Tera) (rateHist T₂) (T₂.pl.ofSlow k sv') t₂) →
      Crossed T₁ k sv → CrossSlope T₁ k sv σv → Crossed T₂ k sv → CrossSlope T₂ k sv σv →
      T₁.pl.ofSlow k (sv + c₁.D) ≤ t₁ → T₂.pl.ofSlow k (sv + c₂.D) ≤ t₂ →
      RunsAgreeUpTo T₁ T₂ k (T₁.pl.ofSlow k sv) →
      T₂.pl.varpiS k = T₁.pl.varpiS k → T₂.pl.psi0 (k + 1) = T₁.pl.psi0 (k + 1) →
      T₂.pl.manStart (k + 1) = T₁.pl.manStart (k + 1) →
      0 < T₁.pl.varpiS k →
      (∀ t ∈ Icc (T₁.pl.ofSlow k sv) (T₁.pl.ofSlow k (sv + min c₁.D c₂.D)),
        ‖historyOf T T₁ b k pn Γ.box.Tera t - historyOf T T₂ b k pn Γ.box.Tera t‖ ≤
          K * |c₁.D - c₂.D|) ∧
      (∀ t ∈ Icc (T₁.pl.ofSlow k sv) (T₁.pl.ofSlow k (sv + c₁.D)),
        ∀ t' ∈ Icc (T₁.pl.ofSlow k sv) (T₁.pl.ofSlow k (sv + c₁.D)),
        ‖historyOf T T₁ b k pn Γ.box.Tera t - historyOf T T₁ b k pn Γ.box.Tera t'‖ ≤
          M * |t - t'|) := by
  classical
  set F := frameOf T b k pn Γ.box.Tera
  set ops := recipeOps g Pr κc χ₀ hχ
  by_cases hF : FrameOK F κc Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv _ _ _ hΓ₁
    exact absurd hΓ₁.frameOK hF
  by_cases hBOK : Γ.box.Valid
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv _ _ _ hΓ₁
    exact absurd hΓ₁.boxOK hBOK
  by_cases hRJ0 : 0 ≤ Γ.RJ
  swap
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv _ h₁ _ hΓ₁
    have htk : T.pl.t k ∈ Icc (T.pl.t k) t₁ := ⟨le_rfl, h₁.2.2.2.1⟩
    have := (hΓ₁.gradJ _ htk ⟨0, by omega⟩).1
    exact absurd (by have h := (norm_nonneg _).trans this; linarith [hΓ₁.ρ_pos]) hRJ0
  set S := Region F Γ.R Γ.γ Γ.c Γ.r₀
  obtain ⟨Lφ, Mφ, hLφ, _, hVreg⟩ := lawV_reg F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hF.R_nonneg hF.c_pos hRJ0
  obtain ⟨L, M, RJ', hL0, hM0, -, hfield⟩ :=
    tower_field F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ
  obtain ⟨Λr, hΛr0, hΛr⟩ :=
    members_close_overTilt_aux_rateLawLip F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ
  set Mυ : ℝ := max Mφ |Γ.R|
  obtain ⟨Rb, Λ₁, Cs, Lc, Ct, Sσ, CsS, LcS, CtS, hRb0, hΛ₁0, hSσ, hCsS0, hLcS0, hCtS0, hRb, hΛ₁, _,
      _, _, hCsle, hLcle, hCtle, hCs, hLc, hCt⟩ :=
    members_close_overTilt_aux_towerConsts F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Mυ
  set Lf : ℝ := max Lφ 0 * (1 + 2 * (Λ₁ * (1 + 1))) + |κc * F.base.A0| +
      (2 * Rb + 2 * (Λ₁ * (1 + 1))) + 2 * (Λ₁ * (1 + 1)) + CtS * (Rb + |Γ.R| * (Λ₁ * (1 + 1))) +
    (4 * (Λ₁ * (1 + 1)) * Γ.γ + 4 * Rb) +
      (Sσ * (4 * LcS * (Λ₁ * (1 + 1)) + 2 * CsS * (4 / g.r₀)) * |Γ.R| + 4 * Sσ * CsS) + 1 with hLf
  have hr0 := g.r₀_pos
  have hSσ0 : 0 ≤ Sσ := by rw [hSσ]; exact Real.sqrt_nonneg _
  have hγ1 : 1 ≤ Γ.γ := (hF.γL_one ⟨0, by omega⟩).trans (hF.γL_le ⟨0, by omega⟩)
  obtain ⟨Bc, Lc', Lcl, BP, LP, Mw, Lw, hBc, -, -, hBP, -, _, -, hcore⟩ :=
    lawV_reg_aux_core F Γ.box hBOK Γ.R Γ.γ Γ.c Γ.r₀ hF.R_nonneg hF.c_pos hRJ0
  obtain ⟨Ba, La, Bs, Ls, hBa, _, hBs, _, haS⟩ :=
    lawW_reg_aux_aW_sig F (R := Γ.R) (γ := Γ.γ) (c := Γ.c) (r₀ := Γ.r₀) (RJ := Γ.RJ)
      (T := Γ.box.Tera) hF.R_nonneg hF.c_pos hRJ0
  obtain ⟨KP, hKP0, hKP⟩ :=
    BoussinesqBlowup.Evolution.Tower.members_close_overTilt_aux_lipD Γ.box.psiLo Γ.box.psiHi
        Γ.box.sigLo Γ.box.sigHi
    Γ.box.Dlo Γ.box.Dhi (-(|Γ.box.varpiHi| * |Γ.box.Tera|)) (|Γ.box.varpiHi| * |Γ.box.Tera|)
      Γ.box.Cfloor Γ.box.Chi
    hBOK.psi hBOK.psiHi hBOK.D hBOK.C
  set Φ := |Γ.box.varpiHi|
  set Ψ := |Γ.box.psiHi|
  set Klaw : ℝ :=
    4 * ((Φ * Ψ + Ψ * Bc) * KP * (Bs + Ψ * BP * Bc + 1 / 2) +
        (Ba + Φ * Ψ * BP + Ψ * BP * Bc) * (Ψ * Bc * KP)) with hKlaw
  set E0 : ℝ := (Lf * Λr + 1) * Klaw with hE0
  have hE00 : 0 ≤ E0 := by positivity
  refine ⟨E0 * |Γ.box.Tera| * Real.exp (L * |Γ.box.Tera|), M,
    mul_nonneg (mul_nonneg hE00 (abs_nonneg _)) (Real.exp_pos _).le, hM0, ?_⟩
  intro T₁ T₂ c₁ c₂ t₁ t₂ sv σv hcwt h₁ hB₁ hΓ₁ hrec₁ hwf₁ hJ₁ hcl₁ h₂ hB₂ hΓ₂ hrec₂ hwf₂ hJ₂ hcl₂
      hx₁ hsl₁ hx₂ hsl₂ hland₁ hland₂ hagree
    hϖeq hψeq hmaneq hϖpos
  have post₁ := run_solvesStagePost Kop hK χ₀ hχ ηc Cg T T₁ b hηb k pn c₁ t₁ Γ h₁ hB₁ hΓ₁ hwf₁ hcl₁
  have post₂ := run_solvesStagePost Kop hK χ₀ hχ ηc Cg T T₂ b hηb k pn c₂ t₂ Γ h₂ hB₂ hΓ₂ hwf₂ hcl₂
  have hofs : ∀ s, T₂.pl.ofSlow k s = T₁.pl.ofSlow k s := by
    intro s; unfold Tower.TowerData.ofSlow; rw [hϖeq, hmaneq]
  have hmono : ∀ s s', s ≤ s' → T₁.pl.ofSlow k s ≤ T₁.pl.ofSlow k s' := by
    intro s s' hss'; unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hss' hϖpos.le; linarith
  have hsmono : ∀ s s', s < s' → T₁.pl.ofSlow k s < T₁.pl.ofSlow k s' := by
    intro s s' hss'; unfold Tower.TowerData.ofSlow
    have := div_lt_div_of_pos_right hss' hϖpos; linarith
  have hD₁ : 0 < c₁.D := c₁.pos
  have hD₂ : 0 < c₂.D := c₂.pos
  have hsv0 : 0 < sv := hx₁.1
  set t0 := T₁.pl.ofSlow k sv with ht0def
  set TE := T₁.pl.ofSlow k (sv + min c₁.D c₂.D)
  have hman_t0 : T₁.pl.manStart (k + 1) ≤ t0 := by
    rw [ht0def]; unfold Tower.TowerData.ofSlow; have := div_nonneg hsv0.le hϖpos.le; linarith
  have htk_man : T.pl.t k < T₁.pl.manStart (k + 1) := h₁.2.2.2.2.1
  have htk_t0 : T.pl.t k ≤ t0 := htk_man.le.trans hman_t0
  have htk_lt_t0 : T.pl.t k < t0 := htk_man.trans_le hman_t0
  have h0t0 : 0 ≤ t0 := hΓ₁.tk_nonneg.trans htk_t0
  have h0t0' : 0 < t0 := hΓ₁.tk_nonneg.trans_lt htk_lt_t0
  have ht0TE' : t0 < TE := hsmono _ _ (by have := lt_min hD₁ hD₂; linarith)
  have ht0TE : t0 ≤ TE := ht0TE'.le
  have hTE₁ : TE ≤ T₁.pl.ofSlow k (sv + c₁.D) := hmono _ _ (by linarith [min_le_left c₁.D c₂.D])
  have hTE₂ : TE ≤ T₂.pl.ofSlow k (sv + c₂.D) := by
    rw [hofs]; exact hmono _ _ (by linarith [min_le_right c₁.D c₂.D])
  have hTEt₁ : TE ≤ t₁ := hTE₁.trans hland₁
  have hTEt₂ : TE ≤ t₂ := hTE₂.trans hland₂
  have ht0t₁ : t0 < t₁ := ht0TE'.trans_le hTEt₁
  have ht0t₂ : t0 < t₂ := ht0TE'.trans_le hTEt₂
  have ht₁era : t₁ ≤ Γ.box.Tera := by linarith [hΓ₁.room, hΓ₁.r_pos]
  have ht₂era : t₂ ≤ Γ.box.Tera := by linarith [hΓ₂.room, hΓ₂.r_pos]
  have hTEera : TE ≤ Γ.box.Tera := hTEt₁.trans ht₁era
  have hman₁ : T₁.pl.manStart (k + 1) ≤ t₁ := hman_t0.trans ht0t₁.le
  have hman₂ : T₂.pl.manStart (k + 1) ≤ t₂ := by rw [hmaneq]; exact hman_t0.trans ht0t₂.le
  set pd₁ := phaseDataOf T₁ k sv σv c₁.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor with hpd₁
  have hpd₂ : phaseDataOf T₂ k sv σv c₂.D Γ.box.Cfloor Γ.box.Chi Γ.box.levFloor =
      { pd₁ with D := c₂.D } := by
    simp only [hpd₁, phaseDataOf, hψeq, hϖeq, hmaneq, hofs]
  have hTx : Γ.box.Tera ≤ Γ.box.TcrossHi :=
    (le_add_of_nonneg_right (div_nonneg zero_le_one hBOK.varpi.le)).trans hBOK.Tx
  have hin₁ : pd₁.InBox Γ.box := by
    refine ⟨hΓ₁.psi0 hman₁, hΓ₁.varpi hman₁, ⟨hΓ₁.manStart hman₁, hman₁.trans ht₁era⟩,
      ⟨h0t0, (ht0TE.trans hTEera).trans hTx⟩, hΓ₁.slope sv σv hx₁ ht0t₁.le hsl₁,
        hΓ₁.D, rfl, rfl, rfl⟩
  have hin₂ : ({ pd₁ with D := c₂.D } : PhaseData).InBox Γ.box := by
    refine ⟨hΓ₁.psi0 hman₁, hΓ₁.varpi hman₁, ⟨hΓ₁.manStart hman₁, hman₁.trans ht₁era⟩,
      ⟨h0t0, (ht0TE.trans hTEera).trans hTx⟩, hΓ₁.slope sv σv hx₁ ht0t₁.le hsl₁,
        hΓ₂.D, rfl, rfl, rfl⟩
  have hψbox := hΓ₁.psi0 hman₁
  have hϖbox := hΓ₁.varpi hman₁
  have hψabs : |T₁.pl.psi0 (k + 1)| ≤ |Γ.box.psiHi| :=
    abs_le_abs hψbox.2 (by linarith [hBOK.psi, hψbox.1])
  have hϖabs : |T₁.pl.varpiS k| ≤ |Γ.box.varpiHi| :=
    abs_le_abs hϖbox.2 (by linarith [hBOK.varpi, hϖbox.1])
  set φ₁ : SteeringLaw F := lawV F pd₁ Γ.RJ
  set φ₂ : SteeringLaw F := lawV F { pd₁ with D := c₂.D } Γ.RJ
  have hreg₁ : LawReg F φ₁ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ := hVreg pd₁ hin₁
  have hreg₂ : LawReg F φ₂ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ := hVreg _ hin₂
  have hlaw : ∀ t ∈ Icc 0 Γ.box.Tera, ∀ z ∈ S, ∀ J D : Fin (F.k + 1) → (R2 →L[ℝ] R2),
      |φ₁ t z J D - φ₂ t z J D| ≤ Klaw * |c₁.D - c₂.D| := by
    intro t ht z hz J D
    obtain ⟨hC0b, -, hC1b, -, hclm, -, hPuB, -, _, -, -, -⟩ := hcore pd₁ hin₁
    obtain ⟨aB, -, sB, -⟩ := haS
    obtain ⟨-, -, -, -, -, -, hPuB', -, hPCB', -, -, -⟩ := hcore _ hin₂
    have hw : ((t, z, J, D) : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ×
        (Fin (F.k + 1) → (R2 →L[ℝ] R2))) ∈
        Icc 0 Γ.box.Tera ×ˢ Region F Γ.R Γ.γ Γ.c Γ.r₀ ×ˢ univ ×ˢ univ :=
          ⟨ht, hz, Set.mem_univ _, Set.mem_univ _⟩
    have hcl : clampC F pd₁ z ∈ Icc Γ.box.Cfloor Γ.box.Chi := hclm (t, z, J, D) hw
    have ht0era : t0 ∈ Icc 0 Γ.box.Tera := ⟨h0t0, ht0TE.trans hTEera⟩
    have hu : T₁.pl.varpiS k * (t - t0) ∈
        Icc (-(|Γ.box.varpiHi| * |Γ.box.Tera|)) (|Γ.box.varpiHi| * |Γ.box.Tera|) := by
      have h1 : |T₁.pl.varpiS k * (t - t0)| ≤ |Γ.box.varpiHi| * |Γ.box.Tera| := by
        rw [abs_mul]
        have hdt : |t - t0| ≤ |Γ.box.Tera| := by
          rw [abs_le]; constructor <;>
              linarith [ht.1, ht.2, ht0era.1, ht0era.2, le_abs_self Γ.box.Tera]
        exact mul_le_mul hϖabs hdt (abs_nonneg _) (abs_nonneg _)
      exact ⟨(abs_le.mp h1).1, (abs_le.mp h1).2⟩
    obtain ⟨hdPu, hdPC⟩ := hKP (T₁.pl.psi0 (k + 1)) hψbox σv (hΓ₁.slope sv σv hx₁ ht0t₁.le hsl₁)
        c₁.D hΓ₁.D c₂.D hΓ₂.D _ hu _ hcl
    have key := members_close_overTilt_aux_lawV_sub F pd₁ Γ.RJ c₂.D t z J D (Φ := Φ) (Ψ := Ψ)
        (Mw := Ba) (Bs := Bs) (BP := BP) (Bc := Bc)
      (KΔ := KP * |c₁.D - c₂.D|) hϖabs hψabs (aB (t, z, J, D) hw) (sB (t, z, J, D) hw)
        (hPuB (t, z, J, D) hw) (hPuB' (t, z, J, D) hw) (hPCB' (t, z, J, D) hw)
        (hC0b (t, z, J, D) hw) (hC1b (t, z, J, D) hw) hdPu hdPC
    refine key.trans (le_of_eq ?_)
    rw [hKlaw]; ring
  set Z₁ := historyOf T T₁ b k pn Γ.box.Tera
  set Z₂ := historyOf T T₂ b k pn Γ.box.Tera
  have hmemZ₁ : ∀ s ∈ Icc 0 t₁, Z₁ s ∈ S :=
    fun s hs ↦ hΓ₁.mem s hs (mem_closedBall_self hΓ₁.r_pos.le)
  have hmemZ₂ : ∀ s ∈ Icc 0 t₂, Z₂ s ∈ S :=
    fun s hs ↦ hΓ₂.mem s hs (mem_closedBall_self hΓ₂.r_pos.le)
  have hFtIn : ∀ j, j ≤ k + 1 → F.tIn j = T.pl.tIn j := fun j hj ↦ by
    change T.pl.tIn (min j (k + 1)) = T.pl.tIn j; rw [min_eq_left hj]
  have htInk : ∀ j, j ≤ k + 1 → T.pl.tIn j ≤ T.pl.t k := fun j hj ↦ by
    have := hF.tIn_mono j (k + 1) hj
    rw [hFtIn j hj, hFtIn (k + 1) le_rfl] at this
    simpa [Tower.TowerData.tIn] using this
  have hFtIn_t0 : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t0 := fun m hm ↦ by
    have hm' : m ≤ k + 1 := hm
    rw [hFtIn m hm']; exact (htInk m hm').trans htk_t0
  have hbase : T₁.pl.base = T₂.pl.base := h₁.1.pl.base.trans h₂.1.pl.base.symm
  have htin : ∀ m, 1 ≤ m → m ≤ k + 1 → T₁.pl.tIn m = T.pl.tIn m ∧ T.pl.tIn m ≤ t0 :=
    fun m hm1 hm ↦ by
    refine ⟨?_, (htInk m hm).trans htk_t0⟩
    change T₁.pl.t (m - 1) = T.pl.t (m - 1)
    exact (h₁.1.pl.times (m - 1) (by omega)).1
  have hZeq : ∀ s ∈ Icc 0 t0, Z₁ s = Z₂ s :=
    historyOf_congr_of_agree T T₁ T₂ b k pn Γ.box.Tera t0 hagree hbase htin
  have hcont₁ : ContinuousOn Z₁ (Icc 0 t0) := hΓ₁.cont.mono (Icc_subset_Icc_right ht0t₁.le)
  have hhist : ∀ s ∈ Icc 0 t0, Z₁ s ∈ S := fun s hs ↦ hmemZ₁ s ⟨hs.1, hs.2.trans ht0t₁.le⟩
  set υ : ℝ → ℝ := rateHist T₁
  have hHist : HistOK F Kop Pr κc ops Z₁ υ t0 Γ.R :=
    members_agree_aux_histOK F Kop Pr κc ops hΓ₁.histOK hFtIn_t0 ht0t₁.le
  have hψs₁ : ContDiffOn ℝ ∞ T₁.pl.ψ (Icc 0 t₁) := h₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψs₂ : ContDiffOn ℝ ∞ T₂.pl.ψ (Icc 0 t₂) := h₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψagree : ∀ s ≤ t0, T₁.pl.ψ s = T₂.pl.ψ s := hagree.1.1
  have hcross₁ := post₁.cross sv σv hman₁ hx₁ hsl₁ ht0t₁
  have hcross₂ := post₂.cross sv σv hman₂ hx₂ hsl₂ (by rw [hofs]; exact ht0t₂)
  rw [hofs] at hcross₂
  have hdψ₁ : ∀ s ∈ Ioo 0 t₁, DifferentiableAt ℝ T₁.pl.ψ s := fun s hs ↦
    (hψs₁.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hdψ₂ : ∀ s ∈ Ioo 0 t₂, DifferentiableAt ℝ T₂.pl.ψ s := fun s hs ↦
    (hψs₂.differentiableOn (by simp) s ⟨hs.1.le, hs.2.le⟩).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hυeq : ∀ s ∈ Icc 0 t0, rateHist T₂ s = υ s := by
    intro s hs
    change deriv T₂.pl.ψ s = deriv T₁.pl.ψ s
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact Filter.EventuallyEq.deriv_eq (Filter.mem_of_superset (Iio_mem_nhds hlt) fun r hr ↦
          (hψagree r (le_of_lt hr)).symm)
    · rw [heq]
      have hd₁ := (hdψ₁ t0 ⟨h0t0', ht0t₁⟩).hasDerivAt
      have hd₂ := (hdψ₂ t0 ⟨h0t0', ht0t₂⟩).hasDerivAt
      have h1 : HasDerivWithinAt T₂.pl.ψ (deriv T₁.pl.ψ t0) (Iic t0) t0 :=
        hd₁.hasDerivWithinAt.congr (fun r hr ↦ (hψagree r hr).symm) (hψagree t0 le_rfl).symm
      rw [← hd₂.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic t0),
          h1.derivWithin (uniqueDiffWithinAt_Iic t0)]
  have hcompat₁ : υ t0 = rateMap F Kop Pr κc ops φ₁ Z₁ υ t0 := by
    change deriv T₁.pl.ψ t0 = _; rw [hcross₁.deriv]
  have hcompat₂ : υ t0 = rateMap F Kop Pr κc ops φ₂ Z₁ υ t0 := by
    rw [← hυeq t0 ⟨h0t0, le_rfl⟩]
    change deriv T₂.pl.ψ t0 = _
    rw [hcross₂.deriv, hpd₂]
    obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Z₂ Z₁
        (rateHist T₂) υ t0
      (fun s hs ↦ (hZeq s hs).symm) hυeq
    obtain ⟨hJ, hD⟩ := hgr t0 ⟨h0t0, le_rfl⟩ hFtIn_t0
    change rateMap F Kop Pr κc ops φ₂ Z₂ (rateHist T₂) t0 = rateMap F Kop Pr κc ops φ₂ Z₁ υ t0
    unfold rateMap
    rw [hJ, hD, ← hZeq t0 ⟨h0t0, le_rfl⟩]
  have adm₁ : ∀ T', T' ≤ t₁ → Kit.VolterraAdm 0 t0 T' Z₁ S Z₁ := fun T' hT' ↦
    ⟨fun s _ ↦ rfl, hΓ₁.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hmemZ₁ s ⟨h0t0.trans hs.1, hs.2.trans hT'⟩⟩
  have adm₂ : ∀ T', T' ≤ t₂ → Kit.VolterraAdm 0 t0 T' Z₁ S Z₂ := fun T' hT' ↦
    ⟨fun s hs ↦ (hZeq s hs).symm, hΓ₂.cont.mono (Icc_subset_Icc_right hT'), fun s hs ↦
      hmemZ₂ s ⟨h0t0.trans hs.1, hs.2.trans hT'⟩⟩
  have hVF : Kit.IsVolterraField (G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ) 0
      t0 TE Z₁ S L M :=
    (hfield φ₁ hreg₁ (Tower.TowerData.cwt T₁) (cwt_centreWeightOK T₁) t0 TE Z₁ υ h0t0 ht0TE hTEera
      hcont₁ hhist hHist hcompat₁).1
  have hυc₁ : ContinuousOn υ (Icc 0 t₁) := hΓ₁.histOK.rate_cont
  have hυc₂ : ContinuousOn (rateHist T₂) (Icc 0 t₂) := hΓ₂.histOK.rate_cont
  have hrow₁ : ∀ s ∈ Ioo t0 (T₁.pl.ofSlow k (sv + c₁.D)),
      HasDerivAt Z₁ (G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) s Z₁ υ) s := fun s hs ↦
    post₁.overTilt sv σv hman₁ hx₁ hsl₁ s ⟨hs.1, lt_min (hs.2.trans_le hland₁) hs.2⟩
  have hrow₂ : ∀ s ∈ Ioo t0 TE,
      HasDerivAt Z₂ (G0 F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) s Z₂ (rateHist T₂)) s :=
    fun s hs ↦ by
    have h := post₂.overTilt sv σv hman₂ hx₂ hsl₂ s ⟨by rw [hofs]; exact hs.1,
        lt_min ((hs.2.trans_le hTE₂).trans_le hland₂) (hs.2.trans_le hTE₂)⟩
    rw [hpd₂] at h
    exact h.congr_deriv (members_agree_aux_G0_cw F Kop Pr κc ops _ (Tower.TowerData.cwt T₂)
        (Tower.TowerData.cwt T₁) s _ _ fun m hm ↦ by
      rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
      · exact (hcwt m (by omega) s ⟨h0t0.trans hs.1.le,
            le_min (hs.2.le.trans hTEt₁) (hs.2.le.trans hTEt₂)⟩).symm
      · have hm : m = k + 1 := by have hFk : F.k = k := rfl; omega
        subst hm
        exact (Tower.TowerData.cwt_congr_of_slow T₁ T₂ (k + 1) s fun _ ↦ by
          rw [Nat.add_sub_cancel, Tower.TowerData.slow_congr_of_varpiS T₁ T₂ k
              hmaneq.symm hϖeq.symm]).symm)
  have hψrow : ∀ {TT : Tower.TowerData g κc Pr} {φ : SteeringLaw F} {cw : ℕ → ℝ → ℝ} {s : ℝ},
      HasDerivAt (historyOf T TT b k pn Γ.box.Tera)
        (G0 F Kop Pr κc ops φ cw s (historyOf T TT b k pn Γ.box.Tera) (rateHist TT)) s →
      rateHist TT s = rateMap F Kop Pr κc ops φ (historyOf T TT b k pn Γ.box.Tera)
        (rateHist TT) s := by
    intro TT φ cw s h
    have h2 := ((ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt s h).deriv
    change deriv TT.pl.ψ s = _
    exact h2
  have hsol₁ : ∀ t ∈ Ioo t0 (T₁.pl.ofSlow k (sv + c₁.D)),
      HasDerivAt Z₁ (G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ t Z₁) t := by
    intro t ht
    have htt₁ : t ≤ t₁ := ht.2.le.trans hland₁
    obtain ⟨-, hG⟩ := members_agree_aux_rate_eq F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ
        Mφ φ₁ hreg₁ (Tower.TowerData.cwt T₁) t0 t Z₁ Z₁ υ υ
      h0t0 ht.1.le (htt₁.trans ht₁era) hcont₁ hhist hHist hcompat₁ (adm₁ t htt₁)
        (hυc₁.mono (Icc_subset_Icc_right htt₁)) (fun _ _ ↦ rfl)
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · rw [← h0]; exact hcompat₁
        · exact hψrow (hrow₁ s ⟨h0, hs.2.trans_lt ht.2⟩))
    rw [hG t ⟨ht.1.le, le_rfl⟩]
    exact hrow₁ t ht
  have hsol₂ : ∀ t ∈ Ioo t0 TE,
      HasDerivAt Z₂ (G F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t0 υ t Z₂) t := by
    intro t ht
    have htt₂ : t ≤ t₂ := ht.2.le.trans hTEt₂
    obtain ⟨-, hG⟩ := members_agree_aux_rate_eq F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ
        Mφ φ₂ hreg₂ (Tower.TowerData.cwt T₁) t0 t Z₁ Z₂ υ (rateHist T₂)
      h0t0 ht.1.le (htt₂.trans ht₂era) hcont₁ hhist hHist hcompat₂ (adm₂ t htt₂)
        (hυc₂.mono (Icc_subset_Icc_right htt₂)) hυeq
      (fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · rw [← h0, hυeq t0 ⟨h0t0, le_rfl⟩, hcompat₂]
          obtain ⟨-, -, hgr⟩ := tower_causal F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Z₂ Z₁
              (rateHist T₂) υ t0
            (fun s hs ↦ (hZeq s hs).symm) hυeq
          obtain ⟨hJ, hD⟩ := hgr t0 ⟨h0t0, le_rfl⟩ hFtIn_t0
          unfold rateMap; rw [hJ, hD, ← hZeq t0 ⟨h0t0, le_rfl⟩]
        · exact hψrow (hrow₂ s ⟨h0, hs.2.trans_lt ht.2⟩))
    rw [hG t ⟨ht.1.le, le_rfl⟩]
    exact hrow₂ t ht
  have hε : ∀ t ∈ Icc t0 TE, ‖G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ t Z₂ -
      G F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t0 υ t Z₂‖ ≤ E0 * |c₁.D - c₂.D| := by
    intro t ht
    have hadm := adm₂ TE hTEt₂
    obtain ⟨hr₁c, hr₁h, hr₁f⟩ :=
      rate_spec F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ₁ hreg₁ t0 TE Z₁ Z₂ υ h0t0
          ht0TE hTEera hcont₁ hhist hHist hcompat₁ hadm
    obtain ⟨hr₂c, hr₂h, hr₂f⟩ :=
      rate_spec F Kop Pr κc ops hK Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ φ₂ hreg₂ t0 TE Z₁ Z₂ υ h0t0
          ht0TE hTEera hcont₁ hhist hHist hcompat₂ hadm
    set r₁ := rateOf F Kop Pr κc ops φ₁ t0 υ Z₂
    set r₂ := rateOf F Kop Pr κc ops φ₂ t0 υ Z₂
    have hMυ1 : Mφ ≤ Mυ := le_max_left _ _
    have hMυ2 : |Γ.R| ≤ Mυ := le_max_right _ _
    have hbd : ∀ (φ : SteeringLaw F) (r : ℝ → ℝ), LawReg F φ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ →
        (∀ s ∈ Icc 0 t0, r s = υ s) →
        (∀ s ∈ Icc t0 TE, r s = rateMap F Kop Pr κc ops φ Z₂ r s) → ∀ s ∈ Icc 0 TE, |r s| ≤ Mυ := by
      intro φ r hφ hrh hrf s hs
      by_cases hst : s ≤ t0
      · rw [hrh s ⟨hs.1, hst⟩]; exact (hHist.rate_bd s ⟨hs.1, hst⟩).trans
            ((le_abs_self _).trans hMυ2)
      · have hs' : s ∈ Icc t0 TE := ⟨le_of_not_ge hst, hs.2⟩
        rw [hrf s hs']
        exact (hφ.bound s ⟨h0t0.trans hs'.1, hs'.2.trans hTEera⟩ (Z₂ s)
            (hadm.mem s hs') _ _).trans hMυ1
    have hdr : ∀ s ∈ Icc 0 TE, |r₁ s - r₂ s| ≤ Λr * (Klaw * |c₁.D - c₂.D|) :=
      hΛr φ₁ φ₂ hreg₁ hreg₂ (Klaw * |c₁.D - c₂.D|) hlaw t0 TE Z₁ Z₂ υ h0t0 ht0TE hTEera hcont₁ hhist
        hHist hcompat₁ hcompat₂ hadm
    have h1 := norm_G0_sub_le F Kop Pr κc ops Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hF Lφ Mφ Mυ Rb Λ₁
        1 Sσ CsS LcS CtS
      hRb0 hΛ₁0 zero_le_one hSσ hCsS0 hLcS0 hCtS0 hRb hΛ₁ Cs Lc Ct hCsle hLcle hCtle hCs hLc hCt
        (Tower.TowerData.cwt T₁) (cwt_centreWeightOK T₁) φ₁ hreg₁ t0 TE Z₁ υ h0t0 hTEera
      hcont₁ hhist hHist Z₂ Z₂ hadm hadm r₁ r₂ hr₁c hr₁h (hbd φ₁ r₁ hreg₁ hr₁h hr₁f) hr₂c hr₂h
        (hbd φ₂ r₂ hreg₂ hr₂h hr₂f) t ht
      (Λr * (Klaw * |c₁.D - c₂.D|)) (fun s _ ↦ by rw [sub_self, norm_zero]; positivity)
      (fun s hs ↦ by rw [one_mul]; exact hdr s ⟨h0t0.trans hs.1, hs.2.trans ht.2⟩)
    have h2 : ‖G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₂ -
        G0 F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t Z₂ r₂‖ ≤ Klaw * |c₁.D - c₂.D| := by
      rw [G0_sub_eq_of_laws F Kop Pr κc ops φ₁ φ₂ (Tower.TowerData.cwt T₁)]
      exact hlaw t ⟨h0t0.trans ht.1, ht.2.trans hTEera⟩ (Z₂ t) (hadm.mem t ht)
          (siteGrads F Kop Pr κc ops Z₂ r₂ t) (nodeGrads F Kop Pr κc ops Z₂ r₂ t)
    change ‖G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₁ -
        G0 F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t Z₂ r₂‖ ≤ E0 * |c₁.D - c₂.D|
    have e1 : G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₁ -
        G0 F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t Z₂ r₂ =
        (G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₁ -
          G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₂) +
          (G0 F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t Z₂ r₂ -
            G0 F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t Z₂ r₂) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [hE0, hLf]; ring
  have hε0 : 0 ≤ E0 * |c₁.D - c₂.D| := mul_nonneg hE00 (abs_nonneg _)
  have hdist := BoussinesqBlowup.Evolution.Tower.volterra_dist_le_of_Ioo
      (G₁ := G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ)
      (G₂ := G F Kop Pr κc ops φ₂ (Tower.TowerData.cwt T₁) t0 υ)
    (a := 0) (t₀ := t0) (T := TE) (h := Z₁) (S := S) (L := L) (ε := E0 * |c₁.D - c₂.D|)
      (f₁ := Z₁) (f₂ := Z₂)
    h0t0 hL0 hε0 hVF.lipschitz (adm₁ TE hTEt₁) (adm₂ TE hTEt₂) hε
    (fun t ht ↦ hsol₁ t ⟨ht.1, ht.2.trans_le hTE₁⟩) (fun t ht ↦ hsol₂ t ht)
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
  · have hT1t₁ : T₁.pl.ofSlow k (sv + c₁.D) ≤ t₁ := hland₁
    have ht0T1 : t0 ≤ T₁.pl.ofSlow k (sv + c₁.D) := hmono _ _ (by linarith)
    have hT1era : T₁.pl.ofSlow k (sv + c₁.D) ≤ Γ.box.Tera := hT1t₁.trans ht₁era
    have hVF1 : Kit.IsVolterraField (G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ) 0 t0
        (T₁.pl.ofSlow k (sv + c₁.D)) Z₁ S L M :=
      (hfield φ₁ hreg₁ (Tower.TowerData.cwt T₁) (cwt_centreWeightOK T₁) t0 _ Z₁ υ h0t0 ht0T1 hT1era
        hcont₁ hhist hHist hcompat₁).1
    have hbd : ∀ t ∈ Ioo t0 (T₁.pl.ofSlow k (sv + c₁.D)),
        ‖G F Kop Pr κc ops φ₁ (Tower.TowerData.cwt T₁) t0 υ t Z₁‖ ≤ M := fun t ht ↦
      hVF1.bounded Z₁ (adm₁ _ hT1t₁) t ⟨ht.1.le, ht.2.le⟩
    have hcT : ContinuousOn Z₁ (Icc t0 (T₁.pl.ofSlow k (sv + c₁.D))) :=
      hΓ₁.cont.mono (Icc_subset_Icc h0t0 hT1t₁)
    exact BoussinesqBlowup.Evolution.Tower.members_close_overTilt_aux_lipT hcT hsol₁ hbd

/-- The amplitude `whatD` of layer `k + 1` is a coordinate of its amplitude propagator in the
history. -/
theorem whatD_eq_coord {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (k : ℕ) (pn : LayerParams) (horizon t : ℝ)
    (ht : T.pl.tIn (k + 1) ≤ t) (htin : T'.pl.tIn (k + 1) = T.pl.tIn (k + 1)) :
    T'.pl.whatD (k + 1) t =
      (YROf (frameOf T b k pn horizon) (historyOf T T' b k pn horizon) (Fin.last k) t) (e 0) 1 := by
  simp only [YROf, historyOf, Tower.TowerData.whatD, Fin.val_last, max_eq_left ht, htin]

/-- That coordinate is 1-Lipschitz on states. -/
theorem coord_sub_le {g : RingGeom} (F : Frame g) (z z' : E F) (i : Fin (F.k + 1)) :
    |((z.2.2.2.2.2 i).2.2 (e 0)) 1 - ((z'.2.2.2.2.2 i).2.2 (e 0)) 1| ≤ ‖z - z'‖ := by
  have hA : ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
    have e1 : (z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2 = ((z - z').2.2.2.2.2 i).2.2 := by rfl
    rw [e1]
    calc ‖((z - z').2.2.2.2.2 i).2.2‖ ≤ ‖((z - z').2.2.2.2.2 i).2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2.2.2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖(z - z').2.2.2.2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2.2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2‖ := norm_snd_le _
      _ ≤ ‖z - z'‖ := norm_snd_le _
  have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
  have h1 : ((z.2.2.2.2.2 i).2.2 (e 0)) 1 - ((z'.2.2.2.2.2 i).2.2 (e 0)) 1 =
      (((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)) 1 := by rfl
  rw [h1]
  calc |(((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)) 1|
      ≤ ‖((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
            (((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)) 1
    _ ≤ ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ * ‖(e 0 : R2)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ := by rw [he, mul_one]
    _ ≤ ‖z - z'‖ := hA

/-- The physical times of two slow times differ by their difference over `varpiS`. -/
theorem ofSlow_sub {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : Tower.TowerData g κc Pr) (k : ℕ)
    (sv D₁ D₂ : ℝ) :
    T'.pl.ofSlow k (sv + D₁) - T'.pl.ofSlow k (sv + D₂) = (D₁ - D₂) / T'.pl.varpiS k := by
  unfold Tower.TowerData.ofSlow; ring

/-- A stage run has not landed before its landing time. -/
theorem notLandedBefore_of_isStageRun {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (Kop : (R2 → ℝ) → R2 → R2)
    (pde : Tower.PDEIface g κc Pr) (T T' : Tower.TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (pn : LayerParams)
    (hrun : T.IsStageRun pde Kop T' k c pn.β pn.Λ pn.aPrev) :
    NotLandedBefore T' k c (T'.pl.t (k + 1)) := by
  obtain ⟨ψref, hinit, _, hexc⟩ := hrun.manoeuvre
  have hϖ := Tower.isPartialRun_of_isStageRun_aux_varpi T'.pl k c.D ψref hinit hexc
  obtain ⟨sv₀, σv₀, hsv, hlt, heq, -, -, hSD⟩ := hexc
  have hx₀ : Crossed T' k sv₀ := ⟨hsv, hlt, heq⟩
  intro sv hx
  rw [crossed_unique T' k hx hx₀, ← hSD]
  unfold Tower.TowerData.ofSlow Tower.TowerData.slow
  unfold Tower.TowerData.varpiS at hϖ ⊢
  rw [mul_div_cancel_left₀ _ hϖ]
  linarith

/-- Two `C^n` functions within `C (t - a)^(n + 1)` of each other on `[a, a + δ]` have the same
derivatives up to order `n` at `a`. -/
theorem iteratedDerivWithin_eq_of_flat_of_le {f g : ℝ → ℝ} {a δ : ℝ} {n : ℕ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ n f (Icc a (a + δ))) (hg : ContDiffOn ℝ n g (Icc a (a + δ)))
    (hflat : ∃ C : ℝ, ∀ t ∈ Icc a (a + δ), |f t - g t| ≤ C * (t - a) ^ (n + 1)) :
    ∀ m : ℕ, m ≤ n → iteratedDerivWithin m f (Icc a (a + δ)) a =
      iteratedDerivWithin m g (Icc a (a + δ)) a := by
  intro m hm
  set I := Icc a (a + δ)
  have haδ : a < a + δ := by linarith
  have haI : a ∈ I := ⟨le_rfl, haδ.le⟩
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc haδ
  have hconv : Convex ℝ I := convex_Icc _ _
  set h : ℝ → ℝ := fun t ↦ f t - g t
  have hhs : ContDiffOn ℝ n h I := hf.sub hg
  obtain ⟨C, hC⟩ := hflat
  have hbig : (fun x ↦ h x) =O[𝓝[I] a] fun x ↦ (x - a) ^ (n + 1) := by
    refine Asymptotics.IsBigO.of_bound |C| (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    have h1 := hC x hx
    have hxa : 0 ≤ x - a := by linarith [hx.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxa _)]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hxa _))
  have key : ∀ N : ℕ, ∀ m, m ≤ N → m ≤ n → iteratedDerivWithin m h I a = 0 := by
    intro N
    induction N with
    | zero =>
      intro m hm _
      have hm0 : m = 0 := by omega
      subst hm0
      rw [iteratedDerivWithin_zero]
      have h1 := hC a haI
      rw [sub_self, zero_pow (by omega), mul_zero] at h1
      exact abs_nonpos_iff.mp h1
    | succ N ih =>
      intro m hm hmn
      rcases Nat.lt_or_ge m (N + 1) with hlt | hge
      · exact ih m (by omega) hmn
      have hmN : m = N + 1 := by omega
      subst hmN
      set D := iteratedDerivWithin (N + 1) h I a
      have hT : ∀ x, taylorWithinEval h (N + 1) I a x =
          (((N + 1).factorial : ℝ)⁻¹ * (x - a) ^ (N + 1)) * D := by
        intro x
        rw [taylor_within_apply, Finset.sum_range_succ]
        have h0 : ∑ k ∈ Finset.range (N + 1), (((k.factorial : ℝ))⁻¹ * (x - a) ^ k) •
            iteratedDerivWithin k h I a = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [ih k (by have := Finset.mem_range.1 hk; omega)
                (by have := Finset.mem_range.1 hk; omega), smul_zero]
        rw [h0, zero_add, smul_eq_mul]
      have hhn : ContDiffOn ℝ ((N + 1 : ℕ) : ℕ∞) h I := hhs.of_le (by exact_mod_cast hmn)
      have hlo := taylor_isLittleO hconv haI hhn
      have h1o : (fun x ↦ x - a) =o[𝓝[I] a] fun _ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have := ((continuous_sub_right a).tendsto a)
        rw [sub_self] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      have hpow : (fun x ↦ (x - a) ^ (n + 1)) =O[𝓝[I] a] fun x ↦ (x - a) ^ (N + 2) := by
        refine Asymptotics.IsBigO.of_bound (|δ| ^ (n - (N + 1)))
            (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
        have hxa : 0 ≤ x - a := by linarith [hx.1]
        have hxδ : x - a ≤ |δ| := (by linarith [hx.2] : x - a ≤ δ).trans (le_abs_self δ)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hxa _),
            abs_of_nonneg (pow_nonneg hxa _),
          show n + 1 = (n - (N + 1)) + (N + 2) by omega, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hxa hxδ _) (pow_nonneg hxa _)
      have hsmall : (fun x ↦ (x - a) ^ (N + 2)) =o[𝓝[I] a] fun x ↦ (x - a) ^ (N + 1) :=
        (h1o.mul_isBigO (Asymptotics.isBigO_refl (fun x ↦ (x - a) ^ (N + 1)) _)).congr
          (fun x ↦ by ring) (fun x ↦ by ring)
      have hho : (fun x ↦ h x) =o[𝓝[I] a] fun x ↦ (x - a) ^ (N + 1) :=
        (hbig.trans hpow).trans_isLittleO hsmall
      have hTo : (fun x ↦ (((N + 1).factorial : ℝ)⁻¹ * D) * (x - a) ^ (N + 1)) =o[𝓝[I] a] fun x ↦
          (x - a) ^ (N + 1) :=
        (hho.sub hlo).congr (fun x ↦ by rw [hT x]; ring) (fun x ↦ rfl)
      by_contra hD0
      set c : ℝ := ((N + 1).factorial : ℝ)⁻¹ * D
      have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by positivity)) hD0
      have hcpos : 0 < |c| / 2 := by have := abs_pos.2 hc0; linarith
      have hev := hTo.def hcpos
      have hev' : ∀ᶠ x in 𝓝[Ioo a (a + δ)] a, |c| * |x - a| ^ (N + 1) ≤
          |c| / 2 * |x - a| ^ (N + 1) := by
        refine (nhdsWithin_mono a Ioo_subset_Icc_self) ?_
        filter_upwards [hev] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow] at hx
        exact hx
      rw [nhdsWithin_Ioo_eq_nhdsGT haδ] at hev'
      obtain ⟨x, hx, hxa⟩ := (hev'.and (Ioo_mem_nhdsGT haδ)).exists
      have hpos : 0 < |x - a| ^ (N + 1) := pow_pos (abs_pos.2 (by linarith [hxa.1])) _
      have : |c| ≤ |c| / 2 := le_of_mul_le_mul_right hx hpos
      linarith [abs_pos.2 hc0]
  have hsub :=
    iteratedDerivWithin_sub haI hU
        ((hf a haI).of_le (by exact_mod_cast hm) : ContDiffWithinAt ℝ (m : ℕ∞) f I a)
    ((hg a haI).of_le (by exact_mod_cast hm) : ContDiffWithinAt ℝ (m : ℕ∞) g I a)
  have h0 := key m m le_rfl hm
  change iteratedDerivWithin m (f - g) I a = 0 at h0
  rw [hsub] at h0
  linarith

/-- A function `C^n` on `[a, c]` and on `[c, b]` whose one-sided derivatives up to order `n` agree
at `c` is `C^n` on `[a, b]`. -/
theorem contDiffOn_Icc_of_jets_agree_of_le {φ : ℝ → ℝ} {a c b : ℝ} {n : ℕ}
    (hac : a < c) (hcb : c < b)
    (h₁ : ContDiffOn ℝ n φ (Icc a c)) (h₂ : ContDiffOn ℝ n φ (Icc c b))
    (hjet : ∀ m : ℕ, m ≤ n → iteratedDerivWithin m φ (Icc a c) c =
      iteratedDerivWithin m φ (Icc c b) c) :
    ContDiffOn ℝ n φ (Icc a b) := by
  classical
  set L : Set ℝ := Icc a c
  set Rr : Set ℝ := Icc c b
  have hUL : UniqueDiffOn ℝ L := uniqueDiffOn_Icc hac
  have hUR : UniqueDiffOn ℝ Rr := uniqueDiffOn_Icc hcb
  set pL := ftaylorSeriesWithin ℝ φ L
  set pR := ftaylorSeriesWithin ℝ φ Rr
  have hpL : HasFTaylorSeriesUpToOn n φ pL L := h₁.ftaylorSeriesWithin hUL
  have hpR : HasFTaylorSeriesUpToOn n φ pR Rr := h₂.ftaylorSeriesWithin hUR
  have hpc : ∀ m, m ≤ n → pL c m = pR c m := by
    intro m hm
    apply ContinuousMultilinearMap.ext_ring
    change iteratedFDerivWithin ℝ m φ L c (fun _ ↦ 1) = iteratedFDerivWithin ℝ m φ Rr c (fun _ ↦ 1)
    rw [← iteratedDerivWithin_eq_iteratedFDerivWithin,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
    exact hjet m hm
  set p : ℝ → FormalMultilinearSeries ℝ ℝ ℝ :=
    fun x m ↦ if m ≤ n then (if x ≤ c then pL x m else pR x m) else 0
  have hpLeq : ∀ x ∈ L, ∀ m, m ≤ n → p x m = pL x m := fun x hx m hm ↦ by grind
  have hpReq : ∀ x ∈ Rr, ∀ m, m ≤ n → p x m = pR x m := fun x hx m hm ↦ by grind
  have hI : Icc a b = L ∪ Rr := (Icc_union_Icc_eq_Icc hac.le hcb.le).symm
  have hcL : closure L = L := isClosed_Icc.closure_eq
  have hcR : closure Rr = Rr := isClosed_Icc.closure_eq
  have H : HasFTaylorSeriesUpToOn n φ p (Icc a b) := by
    refine ⟨fun x hx ↦ ?_, fun m hm x hx ↦ ?_, fun m hm' ↦ ?_⟩
    · rcases le_or_gt x c with hxc | hxc
      · rw [hpLeq x ⟨hx.1, hxc⟩ 0 (Nat.zero_le _)]; exact hpL.zero_eq x ⟨hx.1, hxc⟩
      · rw [hpReq x ⟨hxc.le, hx.2⟩ 0 (Nat.zero_le _)]; exact hpR.zero_eq x ⟨hxc.le, hx.2⟩
    · have hmn : m < n := by exact_mod_cast hm
      have hm1 : m + 1 ≤ n := hmn
      rw [hI]
      refine HasFDerivWithinAt.union ?_ ?_
      · rcases le_or_gt x c with hxc | hxc
        · have hxL : x ∈ L := ⟨hx.1, hxc⟩
          rw [hpLeq x hxL (m + 1) hm1]
          exact (hpL.fderivWithin m hm x hxL).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun y hy ↦ by
              change p y m = pL y m; rw [hpLeq y hy m hmn.le])
            (by change p x m = pL x m; rw [hpLeq x hxL m hmn.le])
        · exact HasFDerivWithinAt.of_notMem_closure
              (by rw [hcL]; exact fun h ↦ absurd h.2 (not_le.2 hxc))
      · rcases lt_or_ge x c with hxc | hxc
        · exact HasFDerivWithinAt.of_notMem_closure
              (by rw [hcR]; exact fun h ↦ absurd h.1 (not_le.2 hxc))
        · have hxR : x ∈ Rr := ⟨hxc, hx.2⟩
          rw [hpReq x hxR (m + 1) hm1]
          exact (hpR.fderivWithin m hm x hxR).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall fun y hy ↦ by
              change p y m = pR y m; rw [hpReq y hy m hmn.le])
            (by change p x m = pR x m; rw [hpReq x hxR m hmn.le])
    · have hmn : m ≤ n := by exact_mod_cast hm'
      rw [hI]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (hpL.cont m hm').congr fun y hy ↦ by change p y m = pL y m; rw [hpLeq y hy m hmn]
      · exact (hpR.cont m hm').congr fun y hy ↦ by change p y m = pR y m; rw [hpReq y hy m hmn]
  exact H.contDiffOn

end Evolution
end Ring
end EulerBlowup
