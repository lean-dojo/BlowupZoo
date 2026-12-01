/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.KinematicsLip

public import EulerBlowup.Evolution.Tower.Field.SteeringRate

/-!
# The tower field is a Volterra field

For a frame passing `FrameOK` and a history with `HistOK`, `tower_field` gives a gradient radius
`RJ` bounding the site and node gradients along admissible paths, and shows that every regular
steering law gives a Volterra field with constants depending only on `Lφ` and `Mφ`. The field stays
below its sup constant and is continuous in time (`norm_G_le_and_continuousOn`), and `G0` is
Lipschitz in the state and the rate (`norm_G0_sub_le`). We also define the time smoothness
`RingRecipeOpsN` of the recipe operations and the class `PathClass` of state paths that are `C^n`
on `[0, T']`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution
variable {g : RingGeom} (F : Frame g)
variable (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc)

/-- Fields whose first jets at 0 differ by `d` have derivatives at 0 within `4 d`. -/
private theorem tower_field_aux_gradDiff {U₁ U₂ : R2 → R2}
    (hU₁ : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ U₁ x q) (Metric.ball (0 : R2) g.R₀))
    (hU₂ : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ U₂ x q) (Metric.ball (0 : R2) g.R₀)) {d : ℝ}
    (hd : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ 1 → |Analysis.mixedPartial a b (fun x ↦ U₁ x q) 0 -
      Analysis.mixedPartial a b (fun x ↦ U₂ x q) 0| ≤ d) :
    ‖fderiv ℝ U₁ 0 - fderiv ℝ U₂ 0‖ ≤ 4 * d := by
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
  refine tower_layers_lip_aux_fderivDiffPt Metric.isOpen_ball U₁ U₂ hU₁ hU₂ h0 h0 d fun q j ↦ ?_
  fin_cases j
  · exact hd q 1 0 (by norm_num)
  · exact hd q 0 1 (by norm_num)

/-- Two states whose components differ by at most `B` are within `B`. -/
private theorem tower_field_aux_normSub (a1 b1 a2 b2 a3 b3 : ℝ) (a4 b4 : R2)
    (a5 b5 : Fin (F.k + 2) → R2)
    (a6 b6 : (i : Fin (F.k + 1)) →
      Analysis.Poly (F.P (i.val + 1)).M × (R2 →L[ℝ] R2) × (R2 →L[ℝ] R2))
    (B : ℝ) (hB : 0 ≤ B)
    (h1 : |a1 - b1| ≤ B) (h2 : |a2 - b2| ≤ B) (h3 : |a3 - b3| ≤ B) (h4 : ‖a4 - b4‖ ≤ B)
    (h5 : ∀ j, ‖a5 j - b5 j‖ ≤ B)
    (h6 : ∀ i, ‖(a6 i).1 - (b6 i).1‖ ≤ B ∧ ‖(a6 i).2.1 - (b6 i).2.1‖ ≤ B ∧
      ‖(a6 i).2.2 - (b6 i).2.2‖ ≤ B) :
    ‖((a1, a2, a3, a4, a5, a6) : E F) - (b1, b2, b3, b4, b5, b6)‖ ≤ B := by
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk]
  exact tower_field_aux_normE F _ B hB h1 h2 h3 h4 (fun j ↦ h5 j) (fun i ↦ h6 i)

/-- The undrifted ring amplitude generator depends continuously on its rates. -/
private theorem tower_field_aux_ampCont {S : Set ℝ} {a b : ℝ → ℝ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) :
    ContinuousOn (fun t ↦ Layer.ampGenRing (a t) (b t) 0) S := by
  refine Evolution.Tower.tower_field_aux_clm_cont fun i j ↦ ?_
  have hent := fun t ↦ (tower_field_aux_amp (a t) (b t)).2.2
  fin_cases i <;> fin_cases j
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ (hent t).1
  · exact ha.congr fun t _ ↦ (hent t).2.2.1
  · exact hb.congr fun t _ ↦ (hent t).2.1
  · exact (continuousOn_const (c := (0 : ℝ))).congr fun t _ ↦ (hent t).2.2.2

/-- On the window the tower field stays below its sup constant and is continuous in time. -/
private theorem norm_G_le_and_continuousOn (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀)
    (Lφ Mφ Mυ : ℝ) (hMυ1 : Mφ ≤ Mυ) (hMυ2 : |R| ≤ Mυ) (Rb Λ₁ Λr Sσ CsS LcS CtS : ℝ) (hRb0 : 0 ≤ Rb)
    (hSσ : Sσ = Real.sqrt (|κc| * |R|)) (hCsS0 : 0 ≤ CsS) (hCtS0 : 0 ≤ CtS)
    (hRb : ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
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
          (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat))
    (Cs Ct : Fin (F.k + 1) → ℝ)
    (hCsle : ∀ i, Cs i ≤ CsS) (hCtle : ∀ i, Ct i ≤ CtS)
    (hCs : ∀ i : Fin (F.k + 1), ∀ (B : BgR g) (D : Evolution.KinData (F.P (i.val + 1)).M) (τ : ℝ),
      τ - B.tIn ≤ T → RegDataR Pr (F.P (i.val + 1)) κc B D τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      ContinuousOn (ops.ad (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ContinuousOn (ops.bd (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm 0 (ops.Gam (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤
        ENNReal.ofReal (Cs i) ∧
        Analysis.cnorm 0 (ops.om (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤ ENNReal.ofReal (Cs i) ∧
        |ops.ad (F.P (i.val + 1)) B D t| ≤ Cs i ∧ |ops.bd (F.P (i.val + 1)) B D t| ≤ Cs i)
    (hCt : ∀ i : Fin (F.k + 1),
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
        ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₁ t G₁‖ ≤ Ct i * J * ‖G₁‖)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) (φ : SteeringLaw F)
            (hφ : LawReg F φ T R γ c r₀ Lφ Mφ) (t₀ T' : ℝ) (h : ℝ → E F) (υh : ℝ → ℝ) (h0 : 0 ≤ t₀)
            (h1 : t₀ ≤ T') (h2 : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
            (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hcompat : υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀) :
    ∀ f : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      (∀ t ∈ Icc t₀ T', ‖G F Kop Pr κc ops φ cw t₀ υh t f‖ ≤ |Mφ| + |κc * F.base.A0| + 4 * Rb +
            CtS * Rb * |R| + 4 * Rb * γ + 4 * Sσ * CsS * |R| + 1) ∧
        ContinuousOn (fun t ↦ G F Kop Pr κc ops φ cw t₀ υh t f) (Icc t₀ T') := by
  classical
  have hSσ0 : 0 ≤ Sσ := by rw [hSσ]; exact Real.sqrt_nonneg _
  set Lp : ℝ := max Lφ 0
  have hγ1 : 1 ≤ γ := (hF.γL_one ⟨0, by omega⟩).trans (hF.γL_le ⟨0, by omega⟩)
  obtain ⟨hFr1, _, hFrc⟩ := tower_field_aux_frame
  set δ₁ : ℝ := Λ₁ * (1 + Λr)
  set M : ℝ := |Mφ| + |κc * F.base.A0| + 4 * Rb + CtS * Rb * |R| + 4 * Rb * γ +
      4 * Sσ * CsS * |R| + 1
  set Lf : ℝ := Lp * (1 + 2 * δ₁) + |κc * F.base.A0| + (2 * Rb + 2 * δ₁) + 2 * δ₁ +
      CtS * (Rb + |R| * δ₁) +
    (4 * δ₁ * γ + 4 * Rb) + (Sσ * (4 * LcS * δ₁ + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS) + 1
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hhR t₀ ⟨h0, le_rfl⟩).1
  have hRabs : |R| = R := abs_of_nonneg hR0
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hrate : ∀ (f : ℝ → E F) (τ : ℝ), t₀ ≤ τ → τ ≤ T' →
      Kit.VolterraAdm 0 t₀ τ h (Region F R γ c r₀) f →
      ContinuousOn (rateOf F Kop Pr κc ops φ t₀ υh f) (Icc 0 τ) ∧
      (∀ s ∈ Icc 0 t₀, rateOf F Kop Pr κc ops φ t₀ υh f s = υh s) ∧
      (∀ s ∈ Icc 0 τ, |rateOf F Kop Pr κc ops φ t₀ υh f s| ≤ Mυ) := by
    intro f τ hτ1 hτ2 hf
    obtain ⟨hc, hh', hfix⟩ :=
      rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ τ h f υh h0 hτ1 (hτ2.trans h2) hh
          hhR hH hcompat hf
    refine ⟨hc, hh', fun s hs ↦ ?_⟩
    by_cases hst : s ≤ t₀
    · rw [hh' s ⟨hs.1, hst⟩]; exact (hH.rate_bd s ⟨hs.1, hst⟩).trans ((le_abs_self R).trans hMυ2)
    · have hs' : s ∈ Icc t₀ τ := ⟨le_of_not_ge hst, hs.2⟩
      rw [hfix s hs']
      exact (hφ.bound s ⟨h0.trans hs'.1, hs'.2.trans (hτ2.trans h2)⟩
          (f s) (hf.mem s hs') _ _).trans hMυ1
  have hrestr : ∀ (f : ℝ → E F) (τ : ℝ), τ ≤ T' → Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      Kit.VolterraAdm 0 t₀ τ h (Region F R γ c r₀) f := fun f τ hτ hf ↦
    ⟨hf.hist, hf.cont.mono (Icc_subset_Icc_right hτ), fun s hs ↦ hf.mem s ⟨hs.1, hs.2.trans hτ⟩⟩
  have hσ : ∀ (f : ℝ → E F) (υ : ℝ → ℝ) (i : Fin (F.k + 1)),
      (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.Aflat =
        (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat →
      |(bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc| ≤ Sσ := by
    intro f υ i hA
    unfold Background.sigma
    rw [hA, abs_of_nonneg (Real.sqrt_nonneg _), hSσ]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hA1, hA2⟩ := hH.Aflat (i.val + 1) (by omega) (by omega)
    calc κc * (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat ≤
          |κc * (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat| := le_abs_self _
      _ = |κc| * |(bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat| := abs_mul _ _
      _ ≤ |κc| * |R| :=
        mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (by linarith), hRabs]; exact hA2) (abs_nonneg _)
  have hpack : ∀ (f : ℝ → E F) (τ : ℝ), t₀ ≤ τ → τ ≤ T' →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      ContinuousOn (rateOf F Kop Pr κc ops φ t₀ υh f) (Icc 0 τ) ∧
      (∀ s ∈ Icc 0 t₀, rateOf F Kop Pr κc ops φ t₀ υh f s = υh s) ∧
      (∀ s ∈ Icc 0 τ, |rateOf F Kop Pr κc ops φ t₀ υh f s| ≤ Mυ) ∧
      Kit.VolterraAdm 0 t₀ τ h (Region F R γ c r₀) f := by
    intro f τ hτ1 hτ2 hf
    have hfτ := hrestr f τ hτ2 hf
    obtain ⟨a, b, c⟩ := hrate f τ hτ1 hτ2 hfτ
    exact ⟨a, b, c, hfτ⟩
  intro f hf
  obtain ⟨hυc, hυh, hυb, -⟩ := hpack f T' h1 le_rfl hf
  set υ := rateOf F Kop Pr κc ops φ t₀ υh f
  obtain ⟨hRD, hvel, hU, hJb, hJc, hDb, hDc, hAf⟩ :=
    hRb t₀ T' h f υh υ h0 h1 h2 hh hhR hH hf hυc hυh hυb
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hft : f t ∈ Region F R γ c r₀ := hf.mem t ht
    have htT : t ∈ Icc 0 T := ⟨h0.trans ht.1, ht.2.trans h2⟩
    have hp1 : 0 ≤ CtS * Rb * |R| := by positivity
    have hp2 : 0 ≤ 4 * Rb * γ := by positivity
    have hp3 : 0 ≤ 4 * Sσ * CsS * |R| := by positivity
    change ‖G0 F Kop Pr κc ops φ cw t f υ‖ ≤ M
    unfold G0
    refine tower_field_aux_normE F _ M (by positivity) ?_ ?_ ?_ ?_ (fun j ↦ ?_) (fun i ↦ ?_)
    · change |rateMap F Kop Pr κc ops φ f υ t| ≤ M
      exact ((hφ.bound t htT (f t) hft _ _).trans (le_abs_self _)).trans
          (by linarith [abs_nonneg (κc * F.base.A0)])
    · change |κc * F.base.A0 * Real.sin (ψOf F f t)| ≤ M
      rw [abs_mul]
      have := Real.abs_sin_le_one (ψOf F f t)
      have : |κc * F.base.A0| * |Real.sin (ψOf F f t)| ≤ |κc * F.base.A0| :=
        mul_le_of_le_one_right (abs_nonneg _) this
      linarith [abs_nonneg Mφ]
    · change |inner ℝ (frameE2 (ψOf F f t))
          (UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t (xcOf F f t))| ≤ M
      refine (abs_real_inner_le_norm _ _).trans ?_
      have := mul_le_mul (hFr1 (ψOf F f t)) ((hU cw hcw).2 t ht) (norm_nonneg _) (by norm_num)
      linarith [abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
    · change ‖UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t
          (xcOf F f t)‖ ≤ M
      linarith [(hU cw hcw).2 t ht, abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
    · change ‖nodeVelOf F f υ j.val (fieldsUpTo F Kop Pr κc ops f υ j.val) t‖ ≤ M
      linarith [(hvel j.val (by omega)).2 t ht, abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
    · have hRI := hRD i
      have htI : t ∈ Icc (F.tIn (i.val + 1)) T' := ⟨(hH.tIn_le _ (by omega)).trans ht.1, ht.2⟩
      have hreg := (hft).2.2.2.2.2 i
      have hjets := fun a b (hab : a + b ≤ (F.P (i.val + 1)).M) ↦ hRI.planar.jets_bd t htI a b hab
      have hJ : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
          |Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) m p q| ≤
              Rb := by
        intro m p q hpq
        rw [tower_field_aux_truncJet _ _ m p q hpq]
        exact (hjets p q hpq).2.1 m
      refine ⟨?_, ?_, ?_⟩
      · change ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
            (bg F Kop Pr κc ops f υ (i.val + 1)).U t (XtOf F f i t)‖ ≤ M
        have h := (hCt i _ _ t (XtOf F f i t) (XtOf F f i t) Rb Rb hJ hJ (fun m p q _ ↦ by
          rw [sub_self, abs_zero]; exact hRb0)).2
        have hX : ‖XtOf F f i t‖ ≤ |R| := hreg.1.trans (le_abs_self R)
        calc _ ≤ Ct i * Rb * ‖XtOf F f i t‖ := h
          _ ≤ CtS * Rb * |R| := mul_le_mul (mul_le_mul_of_nonneg_right (hCtle i) hRb0) hX
              (norm_nonneg _) (by positivity)
          _ ≤ M := by linarith [abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
      · change ‖(fderiv ℝ ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) 0).comp (YOf F f i t)‖ ≤ M
        have hM1' := Evolution.reg_solOp_size_aux_M (F.P (i.val + 1))
        obtain ⟨hgb, -⟩ := tower_field_aux_grad0 (g := g) (I := Icc (F.tIn (i.val + 1)) T')
            (U := (bg F Kop Pr κc ops f υ (i.val + 1)).U)
          (fun t ht ↦ (hRI.smooth_bg t ht).2.2) (B := Rb)
          (fun t ht q a b hab ↦ ((hRI.planar.jets_bd t ht a b (hab.trans hM1')).2.1 q))
            (fun q a b hab ↦ hRI.planar.jU_cont q a b (hab.trans hM1'))
        have hY : ‖YOf F f i t‖ ≤ γ := hreg.2.2.2.2.2.2.2.2.2.1.trans (hF.γL_le i)
        calc _ ≤ ‖fderiv ℝ ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) 0‖ *
              ‖YOf F f i t‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 4 * Rb * γ := mul_le_mul (hgb t htI) hY (norm_nonneg _) (by positivity)
          _ ≤ M := by linarith [abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
      · change ‖(Layer.ampGenRing ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
            ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
              conjFactor F f (i.val + 1) t)
            ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
            ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
              (conjFactor F f (i.val + 1) t)⁻¹) 0).comp
            (YROf F f i t)‖ ≤ M
        have hT' : T' - (bg F Kop Pr κc ops f υ (i.val + 1)).tIn ≤ T := by
          change T' - F.tIn (i.val + 1) ≤ T; linarith [htIn0 (i.val + 1) (by omega)]
        obtain ⟨-, -, hsz⟩ := hCs i (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) T' hT' hRI
        obtain ⟨-, -, had, hbd⟩ := hsz t htI
        have htInI : F.tIn (i.val + 1) ∈ Icc (F.tIn (i.val + 1)) T' := ⟨le_rfl, htI.1.trans htI.2⟩
        obtain ⟨-, -, hcf⟩ := tower_field_aux_cf F f (i.val + 1) (Icc (F.tIn (i.val + 1)) T')
            hRI.xc_cont hRI.node_ok (hRI.node_ok _ htInI)
        obtain ⟨hc1, hc2⟩ := hcf t htI
        have hs : |(bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc| ≤ Sσ :=
          hσ f υ i (hAf i)
        obtain ⟨hAn, -, -⟩ := tower_field_aux_amp
          ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
            (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            conjFactor F f (i.val + 1) t)
          ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
            (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            (conjFactor F f (i.val + 1) t)⁻¹)
        rw [abs_mul, abs_mul, abs_mul, abs_mul] at hAn
        have hYR : ‖YROf F f i t‖ ≤ |R| := hreg.2.2.2.2.2.1.trans (le_abs_self R)
        have h1 : |(bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc| *
            |ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t| *
            |conjFactor F f (i.val + 1) t| ≤ Sσ * CsS * 2 :=
          mul_le_mul (mul_le_mul hs (had.trans (hCsle i)) (abs_nonneg _) hSσ0) hc1 (abs_nonneg _)
                (by positivity)
        have h2 : |(bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc| *
            |ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t| *
            |(conjFactor F f (i.val + 1) t)⁻¹| ≤ Sσ * CsS * 2 :=
          mul_le_mul (mul_le_mul hs (hbd.trans (hCsle i)) (abs_nonneg _) hSσ0) hc2 (abs_nonneg _)
                (by positivity)
        calc _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (Sσ * CsS * 2 + Sσ * CsS * 2) * |R| :=
            mul_le_mul (hAn.trans (add_le_add h1 h2)) hYR (norm_nonneg _) (by positivity)
          _ ≤ M := by linarith [abs_nonneg Mφ, abs_nonneg (κc * F.base.A0)]
  · set I : Set ℝ := Icc t₀ T'
    have hfc : ContinuousOn f I := hf.cont.mono (Icc_subset_Icc_left h0)
    have hψc : ContinuousOn (ψOf F f) I := continuous_fst.comp_continuousOn hfc
    have hlay : ∀ i : Fin (F.k + 1), ContinuousOn (XtOf F f i) I ∧ ContinuousOn (YOf F f i) I ∧
        ContinuousOn (YROf F f i) I := by
      intro i
      have hL : Continuous fun z : E F ↦ z.2.2.2.2.2 i :=
        (continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      exact ⟨(continuous_fst.comp hL).comp_continuousOn hfc,
          ((continuous_fst.comp continuous_snd).comp hL).comp_continuousOn hfc,
        ((continuous_snd.comp continuous_snd).comp hL).comp_continuousOn hfc⟩
    change ContinuousOn (fun t ↦ G0 F Kop Pr κc ops φ cw t f υ) I
    have c1 : ContinuousOn (fun t ↦ rateMap F Kop Pr κc ops φ f υ t) I := by
      have hmap : ContinuousOn (fun t ↦
          ((t, f t, siteGrads F Kop Pr κc ops f υ t, nodeGrads F Kop Pr κc ops f υ t) :
          ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)))) I :=
        continuousOn_id.prodMk (hfc.prodMk ((continuousOn_pi.2 hJc).prodMk (continuousOn_pi.2 hDc)))
      exact hφ.cont.comp hmap fun t ht ↦
          ⟨⟨h0.trans ht.1, ht.2.trans h2⟩, hf.mem t ht, Set.mem_univ _, Set.mem_univ _⟩
    have c2 : ContinuousOn (fun t ↦ κc * F.base.A0 * Real.sin (ψOf F f t)) I :=
      continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hψc)
    have c4 : ContinuousOn (fun t ↦
        UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t (xcOf F f t)) I :=
      (hU cw hcw).1
    have c3 : ContinuousOn (fun t ↦
        inner ℝ (frameE2 (ψOf F f t))
        (UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t (xcOf F f t))) I :=
      (hFrc.comp_continuousOn hψc).inner c4
    have c5 : ContinuousOn (fun t ↦ fun j : Fin (F.k + 2) ↦
        nodeVelOf F f υ j.val (fieldsUpTo F Kop Pr κc ops f υ j.val) t) I :=
      continuousOn_pi.2 fun j ↦ (hvel j.val (by omega)).1
    have c6 : ContinuousOn (fun t ↦ fun i : Fin (F.k + 1) ↦
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops f υ (i.val + 1)).U t (XtOf F f i t),
          (fderiv ℝ ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) 0).comp (YOf F f i t),
          (Layer.ampGenRing
            ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
              (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
              conjFactor F f (i.val + 1) t)
            ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
              (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
              (conjFactor F f (i.val + 1) t)⁻¹) 0).comp (YROf F f i t))) I := by
      refine continuousOn_pi.2 fun i ↦ ?_
      have hRI := hRD i
      obtain ⟨hXc, hYc, hYRc⟩ := hlay i
      have hIi : I ⊆ Icc (F.tIn (i.val + 1)) T' := Icc_subset_Icc_left (hH.tIn_le _ (by omega))
      have hM1' := Evolution.reg_solOp_size_aux_M (F.P (i.val + 1))
      have hjets : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
          ContinuousOn (fun t ↦ Analysis.truncJet (F.P (i.val + 1)).M
            ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) m p q) I := by
        intro m p q hpq
        refine ((hRI.planar.jU_cont m p q hpq).mono hIi).congr fun t _ ↦ ?_
        exact tower_field_aux_truncJet _ _ m p q hpq
      have d1 :=
        (Evolution.truncField_continuousOn (F.P (i.val + 1)).M (F.P (i.val + 1)).M _ I hjets).comp
          (continuousOn_id.prodMk hXc)
        (fun t ht ↦ ⟨ht, Set.mem_univ _⟩)
      obtain ⟨-, hgc⟩ := tower_field_aux_grad0 (g := g) (I := Icc (F.tIn (i.val + 1)) T')
          (U := (bg F Kop Pr κc ops f υ (i.val + 1)).U)
        (fun t ht ↦ (hRI.smooth_bg t ht).2.2) (B := Rb)
        (fun t ht q a b hab ↦ ((hRI.planar.jets_bd t ht a b (hab.trans hM1')).2.1 q))
          (fun q a b hab ↦ hRI.planar.jU_cont q a b (hab.trans hM1'))
      have d2 := (hgc.mono hIi).clm_comp hYc
      have hT' : T' - (bg F Kop Pr κc ops f υ (i.val + 1)).tIn ≤ T := by
        change T' - F.tIn (i.val + 1) ≤ T; linarith [htIn0 (i.val + 1) (by omega)]
      obtain ⟨hadc, hbdc, -⟩ := hCs i (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) T' hT' hRI
      have htInI : F.tIn (i.val + 1) ∈ Icc (F.tIn (i.val + 1)) T' :=
        ⟨le_rfl, (hH.tIn_le _ (by omega)).trans h1⟩
      obtain ⟨hcfc, hcfic, -⟩ :=
        tower_field_aux_cf F f (i.val + 1) (Icc (F.tIn (i.val + 1)) T') hRI.xc_cont hRI.node_ok
            (hRI.node_ok _ htInI)
      have hac : ContinuousOn (fun t ↦ (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
          ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            conjFactor F f (i.val + 1) t) I :=
        ((continuousOn_const.mul hadc).mul hcfc).mono hIi
      have hbc : ContinuousOn (fun t ↦ (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
          ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            (conjFactor F f (i.val + 1) t)⁻¹) I :=
        ((continuousOn_const.mul hbdc).mul hcfic).mono hIi
      have hAc : ContinuousOn (fun t ↦ Layer.ampGenRing
          ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
            (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            conjFactor F f (i.val + 1) t)
          ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
            (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            (conjFactor F f (i.val + 1) t)⁻¹) 0) I := by
        exact tower_field_aux_ampCont hac hbc
      have d3 := hAc.clm_comp hYRc
      exact d1.prodMk (d2.prodMk d3)
    exact c1.prodMk (c2.prodMk (c3.prodMk (c4.prodMk (c5.prodMk c6))))

/-- `G0` is Lipschitz in the state and the rate, for any two bounded rates that agree with the
history. -/
theorem norm_G0_sub_le (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀)
    (Lφ Mφ Mυ : ℝ) (Rb Λ₁ Λr Sσ CsS LcS CtS : ℝ) (hRb0 : 0 ≤ Rb) (hΛ₁0 : 0 ≤ Λ₁) (hΛr0 : 0 ≤ Λr)
    (hSσ : Sσ = Real.sqrt (|κc| * |R|)) (hCsS0 : 0 ≤ CsS) (hLcS0 : 0 ≤ LcS) (hCtS0 : 0 ≤ CtS)
    (hRb : ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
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
          (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat))
    (hΛ₁ : ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh υ υ' : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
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
          nodeGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ₁ * (C + C'))
    (Cs Lc Ct : Fin (F.k + 1) → ℝ)
    (hCsle : ∀ i, Cs i ≤ CsS) (hLcle : ∀ i, Lc i ≤ LcS) (hCtle : ∀ i, Ct i ≤ CtS)
    (hCs : ∀ i : Fin (F.k + 1), ∀ (B : BgR g) (D : Evolution.KinData (F.P (i.val + 1)).M) (τ : ℝ),
      τ - B.tIn ≤ T → RegDataR Pr (F.P (i.val + 1)) κc B D τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      ContinuousOn (ops.ad (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ContinuousOn (ops.bd (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm 0 (ops.Gam (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤
        ENNReal.ofReal (Cs i) ∧
        Analysis.cnorm 0 (ops.om (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤ ENNReal.ofReal (Cs i) ∧
        |ops.ad (F.P (i.val + 1)) B D t| ≤ Cs i ∧ |ops.bd (F.P (i.val + 1)) B D t| ≤ Cs i)
    (hLc : ∀ i : Fin (F.k + 1),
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
            |ops.bd (F.P (i.val + 1)) B₁ D₁ t - ops.bd (F.P (i.val + 1)) B₂ D₂ t| ≤ Lc i * δ)
    (hCt : ∀ i : Fin (F.k + 1),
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
        ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₁ t G₁‖ ≤ Ct i * J * ‖G₁‖)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) (φ : SteeringLaw F)
            (hφ : LawReg F φ T R γ c r₀ Lφ Mφ) (t₀ T' : ℝ) (h : ℝ → E F) (υh : ℝ → ℝ)
            (h0 : 0 ≤ t₀) (h2 : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
            (hH : HistOK F Kop Pr κc ops h υh t₀ R) :
    ∀ f g' : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
            Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) g' →
      ∀ υ υ' : ℝ → ℝ, ContinuousOn υ (Icc 0 T') → (∀ r ∈ Icc 0 t₀, υ r = υh r) →
            (∀ r ∈ Icc 0 T', |υ r| ≤ Mυ) →
        ContinuousOn υ' (Icc 0 T') → (∀ r ∈ Icc 0 t₀, υ' r = υh r) → (∀ r ∈ Icc 0 T', |υ' r| ≤ Mυ) →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g' s‖ ≤ C) →
            (∀ s ∈ Icc t₀ t, |υ s - υ' s| ≤ Λr * C) →
        ‖G0 F Kop Pr κc ops φ cw t f υ - G0 F Kop Pr κc ops φ cw t g' υ'‖ ≤
            (max Lφ 0 * (1 + 2 * (Λ₁ * (1 + Λr))) + |κc * F.base.A0| +
              (2 * Rb + 2 * (Λ₁ * (1 + Λr))) + 2 * (Λ₁ * (1 + Λr)) +
              CtS * (Rb + |R| * (Λ₁ * (1 + Λr))) +
    (4 * (Λ₁ * (1 + Λr)) * γ + 4 * Rb) +
            (Sσ * (4 * LcS * (Λ₁ * (1 + Λr)) + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS) +
            1) * C := by
  classical
  have hSσ0 : 0 ≤ Sσ := by rw [hSσ]; exact Real.sqrt_nonneg _
  set Lp : ℝ := max Lφ 0
  have hLp0 : 0 ≤ Lp := le_max_right _ _
  have hLφLp : Lφ ≤ Lp := le_max_left _ _
  have hγ1 : 1 ≤ γ := (hF.γL_one ⟨0, by omega⟩).trans (hF.γL_le ⟨0, by omega⟩)
  have hr0 := g.r₀_pos
  obtain ⟨hFr1, hFr2, _⟩ := tower_field_aux_frame
  set δ₁ : ℝ := Λ₁ * (1 + Λr) with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  set M : ℝ := |Mφ| + |κc * F.base.A0| + 4 * Rb + CtS * Rb * |R| + 4 * Rb * γ +
      4 * Sσ * CsS * |R| + 1
  set Lf : ℝ := Lp * (1 + 2 * δ₁) + |κc * F.base.A0| + (2 * Rb + 2 * δ₁) + 2 * δ₁ +
      CtS * (Rb + |R| * δ₁) +
    (4 * δ₁ * γ + 4 * Rb) + (Sσ * (4 * LcS * δ₁ + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS) + 1
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hhR t₀ ⟨h0, le_rfl⟩).1
  have hRabs : |R| = R := abs_of_nonneg hR0
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hrestr : ∀ (f : ℝ → E F) (τ : ℝ), τ ≤ T' → Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      Kit.VolterraAdm 0 t₀ τ h (Region F R γ c r₀) f := fun f τ hτ hf ↦
    ⟨hf.hist, hf.cont.mono (Icc_subset_Icc_right hτ), fun s hs ↦ hf.mem s ⟨hs.1, hs.2.trans hτ⟩⟩
  have hσ : ∀ (f : ℝ → E F) (υ : ℝ → ℝ) (i : Fin (F.k + 1)),
      (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.Aflat =
        (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat →
      |(bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc| ≤ Sσ := by
    intro f υ i hA
    unfold Background.sigma
    rw [hA, abs_of_nonneg (Real.sqrt_nonneg _), hSσ]
    refine Real.sqrt_le_sqrt ?_
    obtain ⟨hA1, hA2⟩ := hH.Aflat (i.val + 1) (by omega) (by omega)
    calc κc * (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat ≤
          |κc * (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat| := le_abs_self _
      _ = |κc| * |(bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat| := abs_mul _ _
      _ ≤ |κc| * |R| :=
        mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (by linarith), hRabs]; exact hA2) (abs_nonneg _)
  intro f g' hf hg υ υ' hυc0 hυh hυb0 hυc0' hυh' hυb0' t ht C hC hdυ0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ ⟨le_rfl, ht.1⟩)
  have htT' : t ≤ T' := ht.2
  have htT : t ≤ T := htT'.trans h2
  have hft := hrestr f t htT' hf
  have hgt := hrestr g' t htT' hg
  have hυc := hυc0.mono (Icc_subset_Icc_right htT')
  have hυc' := hυc0'.mono (Icc_subset_Icc_right htT')
  have hυb : ∀ r ∈ Icc 0 t, |υ r| ≤ Mυ := fun r hr ↦ hυb0 r ⟨hr.1, hr.2.trans htT'⟩
  have hυb' : ∀ r ∈ Icc 0 t, |υ' r| ≤ Mυ := fun r hr ↦ hυb0' r ⟨hr.1, hr.2.trans htT'⟩
  have hdυ : ∀ s ∈ Icc 0 t, |υ s - υ' s| ≤ Λr * C := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hυh s ⟨hs.1, hst⟩, hυh' s ⟨hs.1, hst⟩, sub_self, abs_zero]; exact mul_nonneg hΛr0 hC0
    · exact hdυ0 s ⟨le_of_not_ge hst, hs.2⟩
  have hfg : ∀ s ∈ Icc 0 t, ‖f s - g' s‖ ≤ C := by
    intro s hs
    by_cases hst : s ≤ t₀
    · rw [hf.hist s ⟨hs.1, hst⟩, hg.hist s ⟨hs.1, hst⟩, sub_self, norm_zero]; exact hC0
    · exact hC s ⟨le_of_not_ge hst, hs.2⟩
  obtain ⟨hRDf, _, hUf, _, -, _, -, hAff⟩ := hRb t₀ t h f υh υ h0 ht.1 htT hh hhR hH hft hυc hυh hυb
  obtain ⟨hRDg, _, _, _, -, _, -, hAfg⟩ :=
    hRb t₀ t h g' υh υ' h0 ht.1 htT hh hhR hH hgt hυc' hυh' hυb'
  obtain ⟨hclose, hdvel, hdU, hdJ, hdD⟩ :=
    hΛ₁ t₀ t h f g' υh υ υ' h0 ht.1 htT hh hhR hH hft hgt hυc hυc' hυh hυh' hυb hυb' t
        ⟨ht.1, le_rfl⟩ C (Λr * C)
    (fun s hs ↦ hC s hs) (fun s hs ↦ hdυ s ⟨h0.trans hs.1, hs.2⟩)
  have eδ : Λ₁ * (C + Λr * C) = δ₁ * C := by rw [hδ₁]; ring
  rw [eδ] at hclose hdvel hdJ hdD
  have hdU := hdU cw hcw
  rw [eδ] at hdU
  have hδC : 0 ≤ δ₁ * C := by positivity
  have htt : t ∈ Icc t₀ t := ⟨ht.1, le_rfl⟩
  have htT0 : t ∈ Icc 0 T := ⟨h0.trans ht.1, htT⟩
  have hfmem : f t ∈ Region F R γ c r₀ := hf.mem t ht
  have hgmem : g' t ∈ Region F R γ c r₀ := hg.mem t ht
  obtain ⟨c1, -, -, -, -⟩ := tower_layers_lip_aux_comps F (f t) (g' t)
  have hdft : ‖f t - g' t‖ ≤ C := hfg t ⟨h0.trans ht.1, le_rfl⟩
  have hJn : ‖siteGrads F Kop Pr κc ops f υ t - siteGrads F Kop Pr κc ops g' υ' t‖ ≤ δ₁ * C :=
    (pi_norm_le_iff_of_nonneg hδC).2 fun i ↦ by rw [Pi.sub_apply]; exact hdJ i
  have hDn : ‖nodeGrads F Kop Pr κc ops f υ t - nodeGrads F Kop Pr κc ops g' υ' t‖ ≤ δ₁ * C :=
    (pi_norm_le_iff_of_nonneg hδC).2 fun i ↦ by rw [Pi.sub_apply]; exact hdD i
  have q1 : 0 ≤ Lp * (1 + 2 * δ₁) := by positivity
  have q2 : 0 ≤ |κc * F.base.A0| := abs_nonneg _
  have q3 : 0 ≤ CtS * (Rb + |R| * δ₁) := by positivity
  have q4 : 0 ≤ 4 * δ₁ * γ + 4 * Rb := by positivity
  have q5 : 0 ≤ Sσ * (4 * LcS * δ₁ + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS := by positivity
  have hfin : ∀ {a x : ℝ}, 0 ≤ a → a ≤ Lf → x ≤ a * C → x ≤ Lf * C :=
    fun _ haL hx ↦ hx.trans (mul_le_mul_of_nonneg_right haL hC0)
  change ‖G0 F Kop Pr κc ops φ cw t f υ - G0 F Kop Pr κc ops φ cw t g' υ'‖ ≤ Lf * C
  unfold G0
  refine tower_field_aux_normSub F _ _ _ _ _ _ _ _ _ _ _ _ (Lf * C) (by positivity) ?_ ?_ ?_ ?_
      (fun j ↦ ?_) (fun i ↦ ?_)
  · show |rateMap F Kop Pr κc ops φ f υ t - rateMap F Kop Pr κc ops φ g' υ' t| ≤ Lf * C
    have hl := hφ.lip t htT0 (f t) hfmem (g' t) hgmem (siteGrads F Kop Pr κc ops f υ t)
        (siteGrads F Kop Pr κc ops g' υ' t)
      (nodeGrads F Kop Pr κc ops f υ t) (nodeGrads F Kop Pr κc ops g' υ' t)
    refine hfin q1 (by linarith) (hl.trans ?_)
    have hX : 0 ≤ ‖f t - g' t‖ + ‖siteGrads F Kop Pr κc ops f υ t -
        siteGrads F Kop Pr κc ops g' υ' t‖ +
        ‖nodeGrads F Kop Pr κc ops f υ t - nodeGrads F Kop Pr κc ops g' υ' t‖ := by positivity
    refine (mul_le_mul_of_nonneg_right hLφLp hX).trans ?_
    have : ‖f t - g' t‖ + ‖siteGrads F Kop Pr κc ops f υ t - siteGrads F Kop Pr κc ops g' υ' t‖ +
        ‖nodeGrads F Kop Pr κc ops f υ t - nodeGrads F Kop Pr κc ops g' υ' t‖ ≤
          (1 + 2 * δ₁) * C := by linarith
    calc Lp * _ ≤ Lp * ((1 + 2 * δ₁) * C) := mul_le_mul_of_nonneg_left this hLp0
      _ = Lp * (1 + 2 * δ₁) * C := by ring
  · show |κc * F.base.A0 * Real.sin (ψOf F f t) - κc * F.base.A0 * Real.sin (ψOf F g' t)| ≤ Lf * C
    rw [← mul_sub, abs_mul]
    refine hfin q2 (by linarith)
        (mul_le_mul_of_nonneg_left
          ((Real.abs_sin_sub_sin_le _ _).trans (c1.trans hdft)) (abs_nonneg _))
  · change |inner ℝ (frameE2 (ψOf F f t))
        (UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t (xcOf F f t)) -
      inner ℝ (frameE2 (ψOf F g' t))
        (UltAtW F cw g' υ' (F.k + 2)
          (fieldsUpTo F Kop Pr κc ops g' υ' (F.k + 2)) t (xcOf F g' t))| ≤ Lf * C
    refine hfin (a := 2 * Rb + 2 * δ₁) (by positivity) (by linarith)
        ((abs_inner_sub_inner_le _ _ _ _).trans ?_)
    have h1 :=
      mul_le_mul ((hFr2 (ψOf F f t) (ψOf F g' t)).trans
          (mul_le_mul_of_nonneg_left (c1.trans hdft) (by norm_num)))
      ((hUf cw hcw).2 t htt) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (hFr1 (ψOf F g' t)) hdU (norm_nonneg _) (by norm_num)
    linarith
  · show ‖UltAtW F cw f υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops f υ (F.k + 2)) t (xcOf F f t) -
      UltAtW F cw g' υ' (F.k + 2) (fieldsUpTo F Kop Pr κc ops g' υ' (F.k + 2)) t
        (xcOf F g' t)‖ ≤ Lf * C
    exact hfin hδ₁0 (by linarith) hdU
  · show ‖nodeVelOf F f υ j.val (fieldsUpTo F Kop Pr κc ops f υ j.val) t -
        nodeVelOf F g' υ' j.val (fieldsUpTo F Kop Pr κc ops g' υ' j.val) t‖ ≤ Lf * C
    exact hfin hδ₁0 (by linarith) (hdvel j.val (by omega))
  · have hRIf := hRDf i
    have hRIg := hRDg i
    have htI : t ∈ Icc (F.tIn (i.val + 1)) t := ⟨(hH.tIn_le _ (by omega)).trans ht.1, le_rfl⟩
    have hregf := hfmem.2.2.2.2.2 i
    have hregg := hgmem.2.2.2.2.2 i
    have hM1' := Evolution.reg_solOp_size_aux_M (F.P (i.val + 1))
    have hcl := hclose i
    have hJf : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.truncJet (F.P (i.val + 1)).M
            ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) m p q| ≤ Rb :=
          fun m p q hpq ↦ by
      rw [tower_field_aux_truncJet _ _ m p q hpq]; exact ((hRIf.planar.jets_bd t htI p q hpq).2.1 m)
    have hJg : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops g' υ' (i.val + 1)).U t) m p q| ≤
            Rb := fun m p q hpq ↦ by
      rw [tower_field_aux_truncJet _ _ m p q hpq]; exact ((hRIg.planar.jets_bd t htI p q hpq).2.1 m)
    have hJd : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ (F.P (i.val + 1)).M →
        |Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) m p q -
          Analysis.truncJet (F.P (i.val + 1)).M
            ((bg F Kop Pr κc ops g' υ' (i.val + 1)).U t) m p q| ≤
            δ₁ * C := fun m p q hpq ↦ by
      rw [tower_field_aux_truncJet _ _ m p q hpq, tower_field_aux_truncJet _ _ m p q hpq];
          exact hcl.planar.jU t htI m p q hpq
    have hlayd : ‖XtOf F f i t - XtOf F g' i t‖ ≤ C ∧ ‖YOf F f i t - YOf F g' i t‖ ≤ C ∧
        ‖YROf F f i t - YROf F g' i t‖ ≤ C := by
      have h2 : ‖(f t - g' t).2.2.2.2.2‖ ≤ ‖f t - g' t‖ :=
        (norm_snd_le _).trans ((norm_snd_le _).trans
          ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))))
      have hi : ‖(f t - g' t).2.2.2.2.2 i‖ ≤ ‖f t - g' t‖ := (norm_le_pi_norm _ i).trans h2
      exact ⟨((norm_fst_le _).trans hi).trans hdft,
          (((norm_fst_le _).trans (norm_snd_le _)).trans hi).trans hdft,
        (((norm_snd_le _).trans (norm_snd_le _)).trans hi).trans hdft⟩
    obtain ⟨hdX, hdY, hdYR⟩ := hlayd
    refine ⟨?_, ?_, ?_⟩
    · change ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops f υ (i.val + 1)).U t (XtOf F f i t) -
        Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops g' υ' (i.val + 1)).U t (XtOf F g' i t)‖ ≤ Lf * C
      have h := (hCt i _ _ t (XtOf F f i t) (XtOf F g' i t) Rb (δ₁ * C) hJf hJg hJd).1
      refine hfin q3 (by linarith) (h.trans ?_)
      have hXg : ‖XtOf F g' i t‖ ≤ |R| := hregg.1.trans (le_abs_self R)
      calc Ct i * (Rb * ‖XtOf F f i t - XtOf F g' i t‖ + ‖XtOf F g' i t‖ * (δ₁ * C))
          ≤ CtS * (Rb * C + |R| * (δ₁ * C)) :=
            mul_le_mul (hCtle i) (add_le_add (mul_le_mul_of_nonneg_left hdX hRb0)
            (mul_le_mul_of_nonneg_right hXg hδC)) (by positivity) hCtS0
        _ = CtS * (Rb + |R| * δ₁) * C := by ring
    · change ‖(fderiv ℝ ((bg F Kop Pr κc ops f υ (i.val + 1)).U t) 0).comp (YOf F f i t) -
        (fderiv ℝ ((bg F Kop Pr κc ops g' υ' (i.val + 1)).U t) 0).comp (YOf F g' i t)‖ ≤ Lf * C
      obtain ⟨hgbg, -⟩ := tower_field_aux_grad0 (g := g) (I := Icc (F.tIn (i.val + 1)) t)
          (U := (bg F Kop Pr κc ops g' υ' (i.val + 1)).U)
        (fun t ht ↦ (hRIg.smooth_bg t ht).2.2) (B := Rb)
        (fun t ht q a b hab ↦ ((hRIg.planar.jets_bd t ht a b (hab.trans hM1')).2.1 q))
          (fun q a b hab ↦ hRIg.planar.jU_cont q a b (hab.trans hM1'))
      have hgd := tower_field_aux_gradDiff (g := g) (fun q ↦ (hRIf.smooth_bg t htI).2.2 q) (fun q ↦
          (hRIg.smooth_bg t htI).2.2 q)
        (d := δ₁ * C) (fun q a b hab ↦ hcl.planar.jU t htI q a b (hab.trans hM1'))
      have hYf : ‖YOf F f i t‖ ≤ γ := hregf.2.2.2.2.2.2.2.2.2.1.trans (hF.γL_le i)
      refine hfin q4 (by linarith) ((tower_layers_lip_aux_comp_diff _ _ _ _).trans ?_)
      have h1 := mul_le_mul hgd hYf (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul (hgbg t htI) hdY (norm_nonneg _) (by positivity)
      calc _ ≤ 4 * (δ₁ * C) * γ + 4 * Rb * C := add_le_add h1 h2
        _ = (4 * δ₁ * γ + 4 * Rb) * C := by ring
    · change ‖(Layer.ampGenRing ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
          ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            conjFactor F f (i.val + 1) t)
          ((bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc *
          ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t *
            (conjFactor F f (i.val + 1) t)⁻¹) 0).comp (YROf F f i t) -
        (Layer.ampGenRing ((bg F Kop Pr κc ops g' υ' (i.val + 1)).toBackground.sigma κc *
          ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops g' υ' (i.val + 1)) (kinOf F g' i) t *
            conjFactor F g' (i.val + 1) t)
          ((bg F Kop Pr κc ops g' υ' (i.val + 1)).toBackground.sigma κc *
          ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops g' υ' (i.val + 1)) (kinOf F g' i) t *
            (conjFactor F g' (i.val + 1) t)⁻¹) 0).comp (YROf F g' i t)‖ ≤ Lf * C
      set σ := (bg F Kop Pr κc ops f υ (i.val + 1)).toBackground.sigma κc with hσdef
      have hσeq : (bg F Kop Pr κc ops g' υ' (i.val + 1)).toBackground.sigma κc = σ := by
        rw [hσdef]; unfold Background.sigma; rw [hAfg i, hAff i]
      rw [hσeq]
      set adf := ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t
      set adg := ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops g' υ' (i.val + 1)) (kinOf F g' i) t
      set bdf := ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t
      set bdg := ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops g' υ' (i.val + 1)) (kinOf F g' i) t
      set cf := conjFactor F f (i.val + 1) t
      set cg := conjFactor F g' (i.val + 1) t
      have hs : |σ| ≤ Sσ := hσ f υ i (hAff i)
      have hTt : t - (bg F Kop Pr κc ops f υ (i.val + 1)).tIn ≤ T := by
        change t - F.tIn (i.val + 1) ≤ T; linarith [htIn0 (i.val + 1) (by omega)]
      obtain ⟨-, -, hszf⟩ := hCs i (bg F Kop Pr κc ops f υ (i.val + 1)) (kinOf F f i) t hTt hRIf
      obtain ⟨-, -, hszg⟩ := hCs i (bg F Kop Pr κc ops g' υ' (i.val + 1)) (kinOf F g' i) t hTt hRIg
      obtain ⟨-, -, _, _⟩ := hszf t htI
      obtain ⟨-, -, hadg, hbdgb⟩ := hszg t htI
      obtain ⟨-, -, hdad, hdbd⟩ :=
        hLc i (bg F Kop Pr κc ops f υ (i.val + 1)) (bg F Kop Pr κc ops g' υ' (i.val + 1))
            (kinOf F f i) (kinOf F g' i) t
        hTt rfl ((hAff i).trans (hAfg i).symm) hRIf hRIg (δ₁ * C) hδC hcl t htI
      have htInI : F.tIn (i.val + 1) ∈ Icc (F.tIn (i.val + 1)) t := ⟨le_rfl, htI.1⟩
      obtain ⟨-, -, hcff⟩ := tower_field_aux_cf F f (i.val + 1) (Icc (F.tIn (i.val + 1)) t)
          hRIf.xc_cont hRIf.node_ok (hRIf.node_ok _ htInI)
      obtain ⟨-, -, hcfg⟩ := tower_field_aux_cf F g' (i.val + 1) (Icc (F.tIn (i.val + 1)) t)
          hRIg.xc_cont hRIg.node_ok (hRIg.node_ok _ htInI)
      obtain ⟨hcf1, hcf2⟩ := hcff t htI
      obtain ⟨hcg1, hcg2⟩ := hcfg t htI
      have hnd : ∀ u ∈ Icc (F.tIn (i.val + 1)) t, ‖nodeN F f (i.val + 1) u -
          nodeN F g' (i.val + 1) u‖ ≤ C := fun u hu ↦ by
        unfold nodeN
        split <;> exact ((tower_layers_lip_aux_comps F (f u) (g' u)).2.2.2.2 _).trans
            (hfg u ⟨(htIn0 _ (by omega)).trans hu.1, hu.2⟩)
      obtain ⟨hdc, hdci⟩ := tower_field_aux_cfLip F f g' (i.val + 1) t C (hRIf.node_ok t htI)
          (hRIg.node_ok t htI)
        (hRIf.node_ok _ htInI) (hRIg.node_ok _ htInI) (hnd t htI) (hnd _ htInI)
      obtain ⟨-, hlin, -⟩ := tower_field_aux_amp (σ * adf * cf) (σ * bdf * cf⁻¹)
      obtain ⟨hAg, -, -⟩ := tower_field_aux_amp (σ * adg * cg) (σ * bdg * cg⁻¹)
      obtain ⟨hAd, -, -⟩ := tower_field_aux_amp (σ * adf * cf - σ * adg * cg)
          (σ * bdf * cf⁻¹ - σ * bdg * cg⁻¹)
      rw [← hlin] at hAd
      have hprod : ∀ (a a' x x' : ℝ) (Ba Bx da dx : ℝ), |a'| ≤ Ba → |x| ≤ Bx → |a - a'| ≤ da →
          |x - x'| ≤ dx → 0 ≤ Bx → 0 ≤ Ba →
          |σ * a * x - σ * a' * x'| ≤ Sσ * (da * Bx + Ba * dx) := by
        intro a a' x x' Ba Bx da dx ha' hx hda hdx _ _
        have e1 : σ * a * x - σ * a' * x' = σ * ((a - a') * x + a' * (x - x')) := by ring
        rw [e1, abs_mul]
        refine mul_le_mul hs ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hSσ0
        · rw [abs_mul]; exact mul_le_mul hda hx (abs_nonneg _) ((abs_nonneg _).trans hda)
        · rw [abs_mul]; exact mul_le_mul ha' hdx (abs_nonneg _) ((abs_nonneg _).trans ha')
      have hda := hprod adf adg cf cg CsS 2 (LcS * (δ₁ * C)) (4 / g.r₀ * C)
          (hadg.trans (hCsle i)) hcf1
        (hdad.trans (mul_le_mul_of_nonneg_right (hLcle i) hδC)) hdc (by norm_num) hCsS0
      have hdb := hprod bdf bdg cf⁻¹ cg⁻¹ CsS 2 (LcS * (δ₁ * C)) (4 / g.r₀ * C)
          (hbdgb.trans (hCsle i)) hcf2
        (hdbd.trans (mul_le_mul_of_nonneg_right (hLcle i) hδC)) hdci (by norm_num) hCsS0
      have hAgb : ‖Layer.ampGenRing (σ * adg * cg) (σ * bdg * cg⁻¹) 0‖ ≤ 4 * Sσ * CsS := by
        refine hAg.trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul]
        have h1 : |σ| * |adg| * |cg| ≤ Sσ * CsS * 2 :=
          mul_le_mul (mul_le_mul hs (hadg.trans (hCsle i)) (abs_nonneg _) hSσ0) hcg1 (abs_nonneg _)
              (by positivity)
        have h2 : |σ| * |bdg| * |cg⁻¹| ≤ Sσ * CsS * 2 :=
          mul_le_mul (mul_le_mul hs (hbdgb.trans (hCsle i)) (abs_nonneg _) hSσ0) hcg2 (abs_nonneg _)
              (by positivity)
        linarith
      have hYRf : ‖YROf F f i t‖ ≤ |R| := hregf.2.2.2.2.2.1.trans (le_abs_self R)
      refine hfin q5 (by linarith) ((tower_layers_lip_aux_comp_diff _ _ _ _).trans ?_)
      have h1 := mul_le_mul (hAd.trans (add_le_add hda hdb)) hYRf (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hAgb hdYR (norm_nonneg _) (by positivity)
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      ring

/-- Lipschitz step of `tower_field`: the field of two admissible paths within `C` differs by a
multiple of `C`. -/
private theorem tower_field_aux_lipz (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀)
    (Lφ Mφ Mυ : ℝ) (hMυ1 : Mφ ≤ Mυ) (hMυ2 : |R| ≤ Mυ) (Rb Λ₁ Λr Sσ CsS LcS CtS : ℝ) (hRb0 : 0 ≤ Rb)
    (hΛ₁0 : 0 ≤ Λ₁) (hΛr0 : 0 ≤ Λr)
    (hSσ : Sσ = Real.sqrt (|κc| * |R|)) (hCsS0 : 0 ≤ CsS) (hLcS0 : 0 ≤ LcS) (hCtS0 : 0 ≤ CtS)
    (hRb : ∀ (t₀ T' : ℝ) (h Z : ℝ → E F) (υh υ : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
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
          (bg F Kop Pr κc ops h υh (i.val + 1)).toBackground.Aflat))
    (hΛ₁ : ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh υ υ' : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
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
          nodeGrads F Kop Pr κc ops W υ' t i‖ ≤ Λ₁ * (C + C'))
    (hΛr : ∀ (φ : SteeringLaw F), LawReg F φ T R γ c r₀ Lφ Mφ →
      ∀ (t₀ T' : ℝ) (h Z W : ℝ → E F) (υh : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀ →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z →
      Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) W →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖Z s - W s‖ ≤ C) →
        ∀ s ∈ Icc 0 t, |rateOf F Kop Pr κc ops φ t₀ υh Z s -
          rateOf F Kop Pr κc ops φ t₀ υh W s| ≤ Λr * C)
    (Cs Lc Ct : Fin (F.k + 1) → ℝ)
    (hCsle : ∀ i, Cs i ≤ CsS) (hLcle : ∀ i, Lc i ≤ LcS) (hCtle : ∀ i, Ct i ≤ CtS)
    (hCs : ∀ i : Fin (F.k + 1), ∀ (B : BgR g) (D : Evolution.KinData (F.P (i.val + 1)).M) (τ : ℝ),
      τ - B.tIn ≤ T → RegDataR Pr (F.P (i.val + 1)) κc B D τ Rb (γL F r₀ i ^ 2) c (r₀ i) →
      ContinuousOn (ops.ad (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ContinuousOn (ops.bd (F.P (i.val + 1)) B D) (Icc B.tIn τ) ∧
      ∀ t ∈ Icc B.tIn τ, Analysis.cnorm 0 (ops.Gam (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤
        ENNReal.ofReal (Cs i) ∧
        Analysis.cnorm 0 (ops.om (F.P (i.val + 1)) B D (F.Nof i.val) t) ≤ ENNReal.ofReal (Cs i) ∧
        |ops.ad (F.P (i.val + 1)) B D t| ≤ Cs i ∧ |ops.bd (F.P (i.val + 1)) B D t| ≤ Cs i)
    (hLc : ∀ i : Fin (F.k + 1),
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
            |ops.bd (F.P (i.val + 1)) B₁ D₁ t - ops.bd (F.P (i.val + 1)) B₂ D₂ t| ≤ Lc i * δ)
    (hCt : ∀ i : Fin (F.k + 1),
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
        ‖Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M u₁ t G₁‖ ≤ Ct i * J * ‖G₁‖)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) (φ : SteeringLaw F)
            (hφ : LawReg F φ T R γ c r₀ Lφ Mφ) (t₀ T' : ℝ) (h : ℝ → E F) (υh : ℝ → ℝ) (h0 : 0 ≤ t₀)
            (h1 : t₀ ≤ T') (h2 : T' ≤ T)
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
            (hH : HistOK F Kop Pr κc ops h υh t₀ R)
    (hcompat : υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀) :
    ∀ f g' : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
            Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) g' →
      ∀ t ∈ Icc t₀ T', ∀ C : ℝ, (∀ s ∈ Icc t₀ t, ‖f s - g' s‖ ≤ C) →
        ‖G F Kop Pr κc ops φ cw t₀ υh t f - G F Kop Pr κc ops φ cw t₀ υh t g'‖ ≤
            (max Lφ 0 * (1 + 2 * (Λ₁ * (1 + Λr))) + |κc * F.base.A0| +
              (2 * Rb + 2 * (Λ₁ * (1 + Λr))) + 2 * (Λ₁ * (1 + Λr)) +
              CtS * (Rb + |R| * (Λ₁ * (1 + Λr))) +
    (4 * (Λ₁ * (1 + Λr)) * γ + 4 * Rb) +
            (Sσ * (4 * LcS * (Λ₁ * (1 + Λr)) + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS) +
            1) * C := by
  have hrate : ∀ f : ℝ → E F, Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) f →
      ContinuousOn (rateOf F Kop Pr κc ops φ t₀ υh f) (Icc 0 T') ∧
      (∀ s ∈ Icc 0 t₀, rateOf F Kop Pr κc ops φ t₀ υh f s = υh s) ∧
      (∀ s ∈ Icc 0 T', |rateOf F Kop Pr κc ops φ t₀ υh f s| ≤ Mυ) := by
    intro f hf
    obtain ⟨hc, hh', hfix⟩ :=
      rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h f υh h0 h1 h2 hh
          hhR hH hcompat hf
    refine ⟨hc, hh', fun s hs ↦ ?_⟩
    by_cases hst : s ≤ t₀
    · rw [hh' s ⟨hs.1, hst⟩]; exact (hH.rate_bd s ⟨hs.1, hst⟩).trans ((le_abs_self R).trans hMυ2)
    · have hs' : s ∈ Icc t₀ T' := ⟨le_of_not_ge hst, hs.2⟩
      rw [hfix s hs']
      exact (hφ.bound s ⟨h0.trans hs'.1, hs'.2.trans h2⟩ (f s) (hf.mem s hs') _ _).trans hMυ1
  intro f g' hf hg t ht C hC
  obtain ⟨hυc, hυh, hυb⟩ := hrate f hf
  obtain ⟨hυc', hυh', hυb'⟩ := hrate g' hg
  exact norm_G0_sub_le F Kop Pr κc ops T R γ c r₀ hF Lφ Mφ Mυ Rb Λ₁ Λr Sσ CsS LcS CtS hRb0 hΛ₁0 hΛr0
      hSσ hCsS0 hLcS0 hCtS0
    hRb hΛ₁ Cs Lc Ct hCsle hLcle hCtle hCs hLc hCt cw hcw φ hφ t₀ T' h υh h0 h2 hh hhR
      hH f g' hf hg _ _
    hυc hυh hυb hυc' hυh' hυb' t ht C hC
    fun s hs ↦ hΛr φ hφ t₀ T' h f g' υh h0 h1 h2 hh hhR hH hcompat hf hg t ht C hC s
      ⟨h0.trans hs.1, hs.2⟩

/-- The tower field is a Volterra field on the region: for a frame passing `FrameOK` and a history
with `HistOK`, there is a gradient radius `RJ` bounding the site and node gradients along admissible
paths, and every regular steering law gives a Volterra field with constants depending only on `Lφ`,
`Mφ`. -/
theorem tower_field (hK : Ring3D.KaxiFacts g.r₀ Kop) (T R γ c : ℝ) (r₀ : Fin (F.k + 1) → ℝ)
    (hF : FrameOK F κc T R γ c r₀) :
    ∀ (Lφ Mφ : ℝ), ∃ L M RJ : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ 0 ≤ RJ ∧ ∀ (φ : SteeringLaw F),
      LawReg F φ T R γ c r₀ Lφ Mφ →
      ∀ (cw : ℕ → ℝ → ℝ), CentreWeightOK cw →
      ∀ (t₀ T' : ℝ) (h : ℝ → E F) (υh : ℝ → ℝ), 0 ≤ t₀ → t₀ ≤ T' → T' ≤ T →
      ContinuousOn h (Icc 0 t₀) → (∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀) →
      HistOK F Kop Pr κc ops h υh t₀ R →
      υh t₀ = rateMap F Kop Pr κc ops φ h υh t₀ →
        Kit.IsVolterraField (G F Kop Pr κc ops φ cw t₀ υh) 0 t₀ T' h (Region F R γ c r₀) L M ∧
        ∀ (Z : ℝ → E F), Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z → ∀ t ∈ Icc t₀ T',
          siteGrads F Kop Pr κc ops Z (rateOf F Kop Pr κc ops φ t₀ υh Z) t ∈
              Metric.closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ ∧
            nodeGrads F Kop Pr κc ops Z (rateOf F Kop Pr κc ops φ t₀ υh Z) t ∈
              Metric.closedBall (0 : Fin (F.k + 1) → (R2 →L[ℝ] R2)) RJ := by
  classical
  intro Lφ Mφ
  set Mυ : ℝ := max Mφ |R|
  obtain ⟨Rb, hRb0, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  obtain ⟨Λ₁, hΛ₁0, hΛ₁⟩ := tower_layers_lip F Kop Pr κc ops hK T R γ c r₀ hF Mυ
  obtain ⟨Λr, hΛr0, hΛr⟩ := rate_lip F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ
  have hCs' : ∀ i : Fin (F.k + 1), ∃ C : ℝ, 0 ≤ C ∧ _ :=
    fun i ↦ ops.size (F.P (i.val + 1)) (F.Nof i.val) T Rb (γL F r₀ i ^ 2) c (r₀ i) 0
  choose Cs hCs0 hCs using hCs'
  have hLc' : ∀ i : Fin (F.k + 1), ∃ Lc : ℝ, 0 ≤ Lc ∧ _ :=
    fun i ↦ ops.lip (F.P (i.val + 1)) (F.Nof i.val) T Rb (γL F r₀ i ^ 2) c (r₀ i) 0
  choose Lc hLc0 hLc using hLc'
  have hCt' : ∀ i : Fin (F.k + 1), ∃ C : ℝ, 0 ≤ C ∧ _ :=
    fun i ↦ Evolution.truncField_sub_le (F.P (i.val + 1)).M (F.P (i.val + 1)).M
  choose Ct hCt0 hCt using hCt'
  set CsS : ℝ := ∑ i, Cs i
  set LcS : ℝ := ∑ i, Lc i
  set CtS : ℝ := ∑ i, Ct i
  have hCsle : ∀ i, Cs i ≤ CsS :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ Cs i) (fun i _ ↦ hCs0 i) (Finset.mem_univ i)
  have hLcle : ∀ i, Lc i ≤ LcS :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ Lc i) (fun i _ ↦ hLc0 i) (Finset.mem_univ i)
  have hCtle : ∀ i, Ct i ≤ CtS :=
    fun i ↦ Finset.single_le_sum (f := fun i ↦ Ct i) (fun i _ ↦ hCt0 i) (Finset.mem_univ i)
  have hCsS0 : 0 ≤ CsS := Finset.sum_nonneg fun i _ ↦ hCs0 i
  have hLcS0 : 0 ≤ LcS := Finset.sum_nonneg fun i _ ↦ hLc0 i
  have hCtS0 : 0 ≤ CtS := Finset.sum_nonneg fun i _ ↦ hCt0 i
  set Sσ : ℝ := Real.sqrt (|κc| * |R|) with hSσ
  have hγ1 : 1 ≤ γ := (hF.γL_one ⟨0, by omega⟩).trans (hF.γL_le ⟨0, by omega⟩)
  have hr0 := g.r₀_pos
  have hMυ1 : Mφ ≤ Mυ := le_max_left _ _
  have hMυ2 : |R| ≤ Mυ := le_max_right _ _
  refine ⟨max Lφ 0 * (1 + 2 * (Λ₁ * (1 + Λr))) + |κc * F.base.A0| + (2 * Rb + 2 * (Λ₁ * (1 + Λr))) +
      2 * (Λ₁ * (1 + Λr)) + CtS * (Rb + |R| * (Λ₁ * (1 + Λr))) +
    (4 * (Λ₁ * (1 + Λr)) * γ + 4 * Rb) +
      (Sσ * (4 * LcS * (Λ₁ * (1 + Λr)) + 2 * CsS * (4 / g.r₀)) * |R| + 4 * Sσ * CsS) + 1,
      |Mφ| + |κc * F.base.A0| + 4 * Rb + CtS * Rb * |R| + 4 * Rb * γ + 4 * Sσ * CsS * |R| + 1, Rb,
      by positivity, by positivity, hRb0, ?_⟩
  intro φ hφ cw hcw t₀ T' h υh h0 h1 h2 hh hhR hH hcompat
  have hGbc := norm_G_le_and_continuousOn F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ Mυ hMυ1 hMυ2 Rb Λ₁
      Λr Sσ CsS LcS CtS hRb0 hSσ hCsS0 hCtS0
      hRb Cs Ct hCsle hCtle hCs hCt cw hcw φ hφ t₀ T' h υh h0 h1 h2 hh hhR hH hcompat
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact tower_field_aux_lipz F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ Mυ hMυ1 hMυ2 Rb Λ₁ Λr Sσ CsS
        LcS CtS hRb0 hΛ₁0 hΛr0 hSσ hCsS0 hLcS0 hCtS0
      hRb hΛ₁ hΛr Cs Lc Ct hCsle hLcle hCtle hCs hLc hCt cw hcw φ hφ t₀ T' h υh h0 h1 h2
        hh hhR hH hcompat
  · exact fun f hf ↦ (hGbc f hf).1
  · exact fun f hf ↦ (hGbc f hf).2
  · intro Z hZ t ht
    obtain ⟨hυc, hυh, hυfix⟩ :=
      rate_spec F Kop Pr κc ops hK T R γ c r₀ hF Lφ Mφ φ hφ t₀ T' h Z υh h0 h1 h2 hh
          hhR hH hcompat hZ
    have hυb : ∀ s ∈ Icc 0 T', |rateOf F Kop Pr κc ops φ t₀ υh Z s| ≤ Mυ := by
      intro s hs
      by_cases hst : s ≤ t₀
      · rw [hυh s ⟨hs.1, hst⟩]; exact (hH.rate_bd s ⟨hs.1, hst⟩).trans ((le_abs_self R).trans hMυ2)
      · have hs' : s ∈ Icc t₀ T' := ⟨le_of_not_ge hst, hs.2⟩
        rw [hυfix s hs']
        exact (hφ.bound s ⟨h0.trans hs'.1, hs'.2.trans h2⟩ (Z s) (hZ.mem s hs') _ _).trans hMυ1
    obtain ⟨-, -, -, hJb, -, hDb, -, -⟩ := hRb t₀ T' h Z υh _ h0 h1 h2 hh hhR hH hZ hυc hυh hυb
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRb0,
        pi_norm_le_iff_of_nonneg hRb0]
    exact ⟨fun i ↦ hJb i t ht, fun i ↦ hDb i t ht⟩

/-- Time smoothness of the recipe operations: `C^n` along `C^n` data, and one order better for the
vorticity and coefficients. -/
structure RingRecipeOpsN : Prop where
  /-- Along `C^n` nodes the layer and coefficients are `C^n` in time. -/
  famN :
    ∀ (n : ℕ∞) (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ),
    RegDataR Pr p κc B D τ R γ c r₀ →
    ContDiffOn ℝ n D.Xt (Icc B.tIn τ) →
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) →
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) →
    (∀ a b : ℕ, a + b ≤ p.M → ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ n (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn τ)) ∧
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ)) →
    (∀ a b : ℕ, a + b = p.M + 1 → ContDiffOn ℝ n (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ)) →
    ContDiffOn ℝ n B.xc (Icc B.tIn τ) → ContDiffOn ℝ n B.xcdot (Icc B.tIn τ) →
      Evolution.SmoothFamN n (Icc B.tIn τ) univ (ops.Gam p B D Nprev) ∧
      Evolution.SmoothFamN n (Icc B.tIn τ) univ (ops.om p B D Nprev) ∧
        ContDiffOn ℝ n (ops.ad p B D) (Icc B.tIn τ) ∧ ContDiffOn ℝ n (ops.bd p B D) (Icc B.tIn τ)
  /-- Along `C^(n+1)` nodes with `C^n` velocity the layer and coefficients are `C^(n+1)` in time. -/
  famNgain :
    ∀ (n : ℕ) (p : LayerParams) (B : BgR g) (D : Evolution.KinData p.M) (Nprev τ R γ c r₀ : ℝ),
    RegDataR Pr p κc B D τ R γ c r₀ →
    ContDiffOn ℝ (n + 1) D.Xt (Icc B.tIn τ) →
    ContDiffOn ℝ (n + 1) (fun z : ℝ × ℝ ↦ D.Phi z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) →
    ContDiffOn ℝ (n + 1) (fun z : ℝ × ℝ ↦ D.Rhat z.1 z.2) (Icc B.tIn τ ×ˢ Icc B.tIn τ) →
    (∀ a b : ℕ, a + b ≤ p.M + 1 →
      ContDiffOn ℝ (n + 1) (fun t ↦ B.toBackground.jTh a b t) (Icc B.tIn τ)) →
    (∀ a b : ℕ, a + b ≤ p.M →
      (∀ i : Fin 2, ContDiffOn ℝ n (fun t ↦ B.toBackground.jU i a b t) (Icc B.tIn τ)) ∧
      ContDiffOn ℝ n (fun t ↦ B.toBackground.jOm a b t) (Icc B.tIn τ)) →
    ContDiffOn ℝ (n + 1) B.xc (Icc B.tIn τ) → ContDiffOn ℝ n B.xcdot (Icc B.tIn τ) →
      Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ (ops.Gam p B D Nprev) ∧
        Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc B.tIn τ) univ (ops.om p B D Nprev) ∧
        ContDiffOn ℝ (n + 1) (ops.ad p B D) (Icc B.tIn τ) ∧
        ContDiffOn ℝ (n + 1) (ops.bd p B D) (Icc B.tIn τ)

/-- A state path is `C^n` on `[0, T']`, each layer row from its entry time. -/
structure PathClass (n : ℕ∞) (Z : ℝ → E F) (T' : ℝ) : Prop where
  /-- ψ is `C^n`. -/
  ψ : ContDiffOn ℝ n (ψOf F Z) (Icc 0 T')
  /-- The base vorticity amplitude is `C^n`. -/
  Om0 : ContDiffOn ℝ n (Om0Of F Z) (Icc 0 T')
  /-- The base phase offset is `C^n`. -/
  c0 : ContDiffOn ℝ n (cOf F Z) (Icc 0 T')
  /-- The centre is `C^n`. -/
  xc : ContDiffOn ℝ n (xcOf F Z) (Icc 0 T')
  /-- Each node is `C^n` from its entry time. -/
  node : ∀ j : Fin (F.k + 2), ContDiffOn ℝ n (nodeOf F Z j) (Icc (F.tIn j.val) T')
  /-- Each phase jet is `C^n` from its entry time. -/
  Xt : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (XtOf F Z i) (Icc (F.tIn (i.val + 1)) T')
  /-- Each Jacobian is `C^n` from its entry time. -/
  Y : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YOf F Z i) (Icc (F.tIn (i.val + 1)) T')
  /-- Each amplitude propagator is `C^n` from its entry time. -/
  YR : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (YROf F Z i) (Icc (F.tIn (i.val + 1)) T')

/-- The path class passes to shorter intervals. -/
theorem PathClass.mono {n : ℕ∞} {Z : ℝ → E F} {T' T'' : ℝ} (h : PathClass F n Z T')
    (hle : T'' ≤ T') :
    PathClass F n Z T'' := by
  exact ⟨h.ψ.mono (Icc_subset_Icc_right hle), h.Om0.mono (Icc_subset_Icc_right hle),
      h.c0.mono (Icc_subset_Icc_right hle),
    h.xc.mono (Icc_subset_Icc_right hle), fun j ↦ (h.node j).mono (Icc_subset_Icc_right hle),
      fun i ↦ (h.Xt i).mono (Icc_subset_Icc_right hle),
    fun i ↦ (h.Y i).mono (Icc_subset_Icc_right hle), fun i ↦
      (h.YR i).mono (Icc_subset_Icc_right hle)⟩

end Evolution
end Ring
end EulerBlowup
