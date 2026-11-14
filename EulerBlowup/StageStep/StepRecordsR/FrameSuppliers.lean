/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime

public import EulerBlowup.StageStep.StepRecordsR.FrameSuppliers.LawsAndFloors
import EulerBlowup.Layer.TimeRates.JointSmooth.Layer

/-!
# The step facts in the frame of the stage

We assemble the step facts in the frame of the stage (`stepFacts_suppliers_frame_ring`): the phase
box of the stage, the half-size region bounds of the history, the denominator bound and the rate
margin along a run (`stepFacts_suppliers_frame_ring_s_pr_1_aux_den`,
`stepFacts_suppliers_frame_ring_s_pr_1_aux_sigW`) and the live kinematic bounds of the child. The
history, the laws and the floors `sfRcDen` and `sfRcSig` are in
`EulerBlowup.StageStep.StepRecordsR.FrameSuppliers.LawsAndFloors`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open EulerBlowup.Ring.Evolution
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts) (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ)

/-- The denominator floor `sfRcDen · sfRDenFloor` of the stage is positive. -/
private theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_den_pos {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    {T : TowerData g κc Pr}
    {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k) (hκ : 0 < κc) (b : RingBaseParams g)
    (pn : LayerParams) (hψn : 0 < pn.psi0)
    (KD : ℝ) : 0 < sfRcDen g b * sfRDenFloor T k pn KD := by
  have hψk : 0 < (T.pl.P k).psi0 := sfR_book_aux_psi0_prefix_pos hSR hκ k hk le_rfl
  have hXc : 0 < sfRXc pn := by unfold sfRXc; positivity
  have hXp : 0 < sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  have hden : 0 < sfRDenFloor T k pn KD := by unfold sfRDenFloor; positivity
  exact mul_pos (sfR_cden_pos g b) hden

/-- The phase box of the stage built from the slow-rate floor and the level is admissible for every
era `Te ≥ 0`. -/
private theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_boxOK' {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pn : LayerParams) (hψn : 0 < pn.psi0) (KD : ℝ) (hKD : 1 ≤ KD) {Dlo : ℝ}
    (hDlo : Tower.flatScheme.u0 ≤ Dlo)
    (hϖlo : 0 < sfRVarpiLo T k pn) (Dhi Te : ℝ) :
    0 ≤ Te → (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).Valid := by
  intro hTe
  have hψk : 0 < (T.pl.P k).psi0 := sfR_book_aux_psi0_prefix_pos hSR hκ k hk le_rfl
  have hXc : 0 ≤ sfRXc pn := by unfold sfRXc; positivity
  have hXp : 0 ≤ sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  have hZ : 0 < flatZ := flatZ_pos
  have hσH : 0 ≤ sfRCSig T k pn KD := by
    unfold sfRCSig
    positivity
  exact sfR_book_aux_boxOK hk hSR hκ hDlo hσH hlev (by norm_num) (by norm_num) hTe

/-- For phase data in the box of the stage and `C ∈ [1/4, 9]`, the slope `|∂_C Ψ|` of the flat
control is at most the stage bound `sfRBd`. -/
private theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_dPsiC_bound {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pn : LayerParams) (hψn : 0 < pn.psi0) (KD : ℝ) (hKD : 1 ≤ KD) {Dlo : ℝ}
    (hDlo : Tower.flatScheme.u0 ≤ Dlo)
    (hϖlo : 0 < sfRVarpiLo T k pn) (Dhi Te : ℝ) (hDhi : Dhi ≤ Tower.flatScheme.Dhi)
    (hTe : 0 ≤ Te) :
    ∀ pd : Evolution.Tower.PhaseData,
      pd.InBox (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te) →
      ∀ u : ℝ, ∀ C ∈ Icc (1 / 4 : ℝ) 9, |Evolution.Tower.dPsiC pd u C| ≤ sfRBd T k pn KD := by
  set box := sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te with hboxdef
  have hbox : box.Valid := stepFacts_suppliers_frame_ring_s_nr_2_aux_boxOK' hk hSR hκ pn hψn KD hKD
      hDlo hϖlo Dhi Te hTe
  set Cfloor : ℝ := 1 / 4 with hCf
  have hC : 0 < Cfloor := by norm_num
  have hσH : 0 ≤ sfRCSig T k pn KD := by
    have h := hbox.sig; simp only [hboxdef, sfRBox] at h; linarith
  have hpsiHi : box.psiHi ≤ 1 / 100 := sfR_book_aux_psiHi_09 hk hSR hκ
  have hpsiHi0 : 0 < box.psiHi := by
    have hθ : 0 < T.pl.steerSched (k + 1) :=
      sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
    have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
    change 0 < T.pl.steerSched (k + 1) * (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^
        (-(1 / 3 : ℝ)); positivity
  set S : ℝ := max |box.sigLo| |box.sigHi| with hS
  set Pm : ℝ := 1 + S * box.Dhi with hPm
  intro pd hpd s C hCmem
  have key : |Evolution.Tower.dPsiC pd s C| ≤ |box.psiHi| * |Pm| / Cfloor ^ 2 := by
    have hψ0 : 0 < pd.psi0 := hbox.psi.trans_le hpd.psi.1
    have hψhi : pd.psi0 ≤ |box.psiHi| := hpd.psi.2.trans (le_abs_self _)
    have hCpos : 0 < C := hC.trans_le hCmem.1
    have hC2 : Cfloor ^ 2 ≤ C ^ 2 := by nlinarith [hCmem.1]
    unfold Evolution.Tower.dPsiC Evolution.Tower.PsiProf
    by_cases hs : s ≤ Evolution.Tower.svOf pd
    · simp only [ite_eq_left hs, deriv_const]
      simp only [abs_zero, ge_iff_le]; positivity
    · simp only [ite_eq_right hs]
      set u := s - Evolution.Tower.svOf pd
      set a : ℝ := Real.tan pd.psi0 / pd.psi0 * (1 - flatStep (u / u0)) with ha
      set P : ℝ := (1 + flatHump pd.sigv pd.D u) * flatStep (u / u0) with hP
      have hβ : ∀ C', flatBeta pd.psi0 pd.sigv pd.D u C' = a * C' + P := fun C' ↦ by
        simp only [flatBeta, ha, hP]; ring
      have hg : HasDerivAt (fun C' ↦ pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C' / C')
          (-(pd.psi0 * P) / C ^ 2) C := by
        have h1 : HasDerivAt (fun C' ↦ pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C')
            (pd.psi0 * a) C := by
          have : (fun C' ↦ pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C') = fun C' ↦
              pd.psi0 * a * C' + pd.psi0 * P := by
            grind
          rw [this]
          simpa using ((hasDerivAt_id C).const_mul (pd.psi0 * a)).add_const (pd.psi0 * P)
        have h2 := h1.div (hasDerivAt_id C) hCpos.ne'
        refine h2.congr_deriv ?_
        simp only [id, hβ]; field_simp; ring
      have hF : HasDerivAt (fun C' ↦ pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D u C')
          (pd.psi0 * (1 / (1 + (pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) *
            (-(pd.psi0 * P) / C ^ 2) / pd.psi0)) C := by
        unfold flatOverTiltControl
        exact (hg.arctan.div_const pd.psi0).const_mul pd.psi0
      rw [hF.deriv]
      have hq : 0 < 1 + (pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2 := by positivity
      rw [show pd.psi0 * (1 / (1 + (pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) *
          (-(pd.psi0 * P) / C ^ 2) / pd.psi0)
          = -(pd.psi0 * P / C ^ 2) /
            (1 + (pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) by field_simp]
      rw [abs_div, abs_neg, abs_of_pos hq]
      have hPb : |P| ≤ Pm := by
        have hσ : |pd.sigv| ≤ S := by
          rw [abs_le]; constructor
          · have := neg_abs_le box.sigLo; linarith [hpd.sig.1, le_max_left |box.sigLo| |box.sigHi|]
          · linarith [hpd.sig.2, le_abs_self box.sigHi, le_max_right |box.sigLo| |box.sigHi|]
        exact dPsiC_box_bound_aux_P S box.Dhi pd.sigv pd.D u hσ (hbox.D.trans_le hpd.D.1) hpd.D.2
      have hPm0 : 0 ≤ Pm := (abs_nonneg _).trans hPb
      calc |pd.psi0 * P / C ^ 2| / (1 + (pd.psi0 * flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2)
          ≤ |pd.psi0 * P / C ^ 2| := div_le_self (abs_nonneg _) (by nlinarith)
        _ = pd.psi0 * |P| / C ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos hψ0, abs_of_pos (pow_pos hCpos 2)]
        _ ≤ |box.psiHi| * |Pm| / Cfloor ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : |P| ≤ |Pm| := hPb.trans (le_abs_self _)
            have h3 : pd.psi0 * |P| ≤ |box.psiHi| * |Pm| :=
              mul_le_mul hψhi this (abs_nonneg _) (abs_nonneg _)
            exact mul_le_mul h3 hC2 (by positivity) (by positivity)
  refine key.trans ?_
  have hSeq : S = sfRCSig T k pn KD := by
    rw [hS]; change max |-(sfRCSig T k pn KD)| |sfRCSig T k pn KD| = _
    rw [abs_neg, max_self, abs_of_nonneg hσH]
  have hDhi0 : 0 < Dhi := hbox.D.trans_le (hpd.D.1.trans hpd.D.2)
  have hDhi16 : Dhi ≤ 16 / 10 := hDhi.trans (by rw [Tower.flatScheme.Dhi_eq]; norm_num)
  have hPmval : Pm = 1 + sfRCSig T k pn KD * Dhi := by rw [hPm, hSeq, hboxdef]; rfl
  have hPm0 : 0 ≤ Pm := by rw [hPmval]; positivity
  have hPmle : Pm ≤ 1 + 16 / 10 * sfRCSig T k pn KD := by nlinarith
  rw [abs_of_pos hpsiHi0, abs_of_nonneg hPm0, hCf]
  unfold sfRBd
  have h1 : box.psiHi * Pm ≤ 1 * (1 + 16 / 10 * sfRCSig T k pn KD) :=
    mul_le_mul (hpsiHi.trans (by norm_num)) hPmle hPm0 zero_le_one
  have : box.psiHi * Pm / (1 / 4) ^ 2 = 16 * (box.psiHi * Pm) := by norm_num; ring
  rw [this]; linarith

/-- Scalar bounds along a partial run with `|ψ'| ≤ 1/2`: the steering angle stays below
`1/4 + ∑_j 2 steerSched_j 𝔄_{j-1}^(-1/3) + Tlen/2` and the base shear below
`3.3 √(κ_c A₀) + κ_c A₀ Tlen`. -/
private theorem stepFacts_suppliers_frame_ring_s_nr_2_aux_scalars {g : RingGeom} {κc : ℝ}
    {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K : KOp)
    {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k) (hSR : T.StateRed Cn k)
    {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ Λ' : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β Λ' pn.aPrev t₁)
    (Tlen : ℝ) (ht1T : t₁ ≤ T.pl.t k + Tlen)
    (hstage : ∀ u ∈ Icc (T.pl.t k) t₁, |deriv T'.pl.ψ u| ≤ 1 / 2) :
    ∀ s ∈ Icc 0 t₁,
      |T'.pl.ψ s| ≤ 1 / 4 + (∑ j ∈ Finset.Icc 1 k,
          2 * (T.pl.steerSched j * T.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ)))) + Tlen / 2 ∧
      |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (κc * T.pl.base.A0) + κc * T.pl.base.A0 * Tlen := by
  obtain ⟨hag, -, -, htk, -, -, -, -, -, -, -, -, hCinf, ⟨hdtk, hdt₁, -⟩, -⟩ := id hrun
  have ht0 : T.pl.t 0 = 0 := hSR.t_zero
  have htkpos : 0 < T.pl.t k := by
    rw [← ht0]; exact hSR.t_mono (show 0 ∈ {i | i ≤ k} from Nat.zero_le k) (show k ∈
        {i | i ≤ k} from le_refl k) (by omega)
  have hctl : ∀ t' ≤ T.pl.t k, T'.pl.ψ t' = T.pl.ψ t' := hag.pl.control
  have hbase : T'.pl.base = T.pl.base := hag.pl.base
  have hκ : 0 < κc := sfR_book_aux_kappa_pos hSR
  have hA0 : 0 < T.pl.base.A0 := lt_of_lt_of_le one_pos T.pl.base.A0_ge
  set Sψ : ℝ := ∑ j ∈ Finset.Icc 1 k, 2 * (T.pl.steerSched j * T.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ)))
  have hψpre : ∀ s ∈ Icc 0 (T.pl.t k), |T'.pl.ψ s| ≤ 1 / 4 + Sψ := fun s hs ↦ by
    rw [hctl s hs.2]; exact hSR.S9_sup s hs
  have hOm_eq : ∀ s ∈ Icc 0 (T.pl.t k), T'.pl.Om0 s = T.pl.Om0 s := fun s hs ↦ by
    unfold Tower.TowerData.Om0; rw [hbase]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hs.1] at hτ
    show Real.sin (T'.pl.ψ τ) = Real.sin (T.pl.ψ τ)
    rw [hctl τ (hτ.2.trans hs.2)]
  have hOmpre : ∀ s ∈ Icc 0 (T.pl.t k), |T'.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (κc * T.pl.base.A0) :=
    fun s hs ↦ by
    rw [hOm_eq s hs]
    calc |T.pl.Om0 s| ≤ 3.3 * Real.sqrt (κc * T.pl.base.A0) := hSR.abs_Om0_le s hs
      _ = 33 / 10 * Real.sqrt (κc * T.pl.base.A0) := by norm_num
  have hdiff : ∀ x ∈ Icc (T.pl.t k) t₁, DifferentiableAt ℝ T'.pl.ψ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with h1 | h1
    · rw [← h1]; exact hdtk
    · rcases lt_or_eq_of_le hx.2 with h2 | h2
      · exact (hCinf.differentiableOn (by simp)).differentiableAt
            (Icc_mem_nhds (htkpos.trans h1) h2)
      · rw [h2]; exact hdt₁
  have hmv : ∀ s ∈ Icc (T.pl.t k) t₁, |T'.pl.ψ s - T'.pl.ψ (T.pl.t k)| ≤ 1 / 2 * (s - T.pl.t k) :=
    fun s hs ↦ by
    have h := (convex_Icc (T.pl.t k) t₁).norm_image_sub_le_of_norm_deriv_le (fun x hx ↦ hdiff x hx)
      (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hstage x hx) (left_mem_Icc.2 htk) hs
    have h0 : (0 : ℝ) ≤ s - T.pl.t k := by linarith [hs.1]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0] at h
    exact h
  have hψcont : ContinuousOn T'.pl.ψ (Icc 0 t₁) := hCinf.continuousOn
  intro s hs
  refine ⟨?_, ?_⟩
  · rcases le_or_gt s (T.pl.t k) with hsk | hsk
    · have := hψpre s ⟨hs.1, hsk⟩; linarith
    · have h1 := hmv s ⟨hsk.le, hs.2⟩
      have h2 := hψpre (T.pl.t k) ⟨htkpos.le, le_rfl⟩
      have h3 : |T'.pl.ψ s| ≤ |T'.pl.ψ (T.pl.t k)| + |T'.pl.ψ s - T'.pl.ψ (T.pl.t k)| := by grind
      have h4 : 1 / 2 * (s - T.pl.t k) ≤ Tlen / 2 := by linarith [hs.2]
      linarith
  · rcases le_or_gt s (T.pl.t k) with hsk | hsk
    · have := hOmpre s ⟨hs.1, hsk⟩; nlinarith [mul_pos hκ hA0]
    · have hint : ∀ a b, a ∈ Icc 0 t₁ → b ∈ Icc 0 t₁ →
          IntervalIntegrable (fun τ ↦ Real.sin (T'.pl.ψ τ)) MeasureTheory.volume a b :=
        fun a b ha hb ↦
          ((Real.continuous_sin.comp_continuousOn hψcont).mono
            (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hsplit : T'.pl.Om0 s = T'.pl.Om0 (T.pl.t k) + κc * T'.pl.base.A0 * ∫ τ in (T.pl.t k)..s,
          Real.sin (T'.pl.ψ τ) := by
        unfold Tower.TowerData.Om0
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint 0 (T.pl.t k) ⟨le_rfl, htkpos.le.trans htk⟩ ⟨htkpos.le, htk⟩)
          (hint (T.pl.t k) s ⟨htkpos.le, htk⟩ hs)]
        ring
      have hI : |∫ τ in (T.pl.t k)..s, Real.sin (T'.pl.ψ τ)| ≤ 1 * |s - T.pl.t k| := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T.pl.t k) (b := s)
            (f := fun τ ↦ Real.sin (T'.pl.ψ τ)) (C := 1)
          (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
        rwa [Real.norm_eq_abs] at this
      rw [abs_of_nonneg (by linarith [hsk.le] : 0 ≤ s - T.pl.t k), one_mul] at hI
      have h2 := hOmpre (T.pl.t k) ⟨htkpos.le, le_rfl⟩
      rw [hsplit, hbase]
      have h3 : |κc * T.pl.base.A0 * ∫ τ in (T.pl.t k)..s, Real.sin (T'.pl.ψ τ)| ≤
          κc * T.pl.base.A0 * Tlen := by
        rw [abs_mul, abs_of_pos (mul_pos hκ hA0)]
        exact mul_le_mul_of_nonneg_left (hI.trans (by linarith [hs.2])) (mul_pos hκ hA0).le
      exact (abs_add_le _ _).trans (add_le_add h2 h3)

/-- Along a run whose kinematic recipes satisfy the half-size bounds and whose nodes stay within
`R₀/4`, every history state lies in the half-size part of the frame region. -/
private theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_half {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cr Cn : ℝ → ℝ) (T T' : TowerData g b.kapC Pr) (k : ℕ) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ Te Λ' R cst KX γR Kφ : ℝ)
    (CM : ℕ → ℝ) (hCM : ∀ M, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
          (hreg : T'.RunRegular k t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hrecPDE : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m t₁)
    (hT1k : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ (T.pl.P m).M ∧
          8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell ≤ 1 ∧
      (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
        (2 * CM (T.pl.P m).M * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
          (8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell)) ≤ 1 / 32)
    (hRk : ∀ m, 1 ≤ m → m ≤ k → 2 * (Real.exp 2 * sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β)) ≤ R)
    (hpnM : (T'.pl.P (k + 1)).M = pn.M)
    (Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁))
          (hRw : T'.IsKinOnRing (k + 1) t₁ Rw)
    (hlive : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁,
      ‖Rw.Xt t‖ ≤ KX ∧
      (IsUnit (Rw.Phi t (T'.pl.tIn (k + 1))) ∧ ‖Rw.Phi t (T'.pl.tIn (k + 1))‖ ≤ pn.gammaStar ∧
        ‖Ring.inverse (Rw.Phi t (T'.pl.tIn (k + 1)))‖ ≤ pn.gammaStar) ∧
      (IsUnit (Rw.Rtil t (T'.pl.tIn (k + 1))) ∧ Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1))) =
          Rw.Rtil (T'.pl.tIn (k + 1)) t ∧
        ‖Rw.Rtil t (T'.pl.tIn (k + 1))‖ ≤ γR ∧
          ‖Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1)))‖ ≤ γR) ∧
      (∀ Xb : ℝ, 0 ≤ Xb → ‖Rw.Xt t‖ ≤ Xb →
          Xb * (2 * CM pn.M * Xb * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32 →
        ∀ x ∈ Metric.ball (0 : R2) (8 * pn.gammaStar ^ 2 * pn.ell), 1 / 8 ≤
          Layer.gradSq (Rw.X t) x) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖)
    (hKX0 : 0 ≤ KX) (hRK : 2 * KX ≤ R) (hRγ : 2 * γR ≤ R)
    (hndL : KX * (2 * CM pn.M * KX * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32)
    (hcst : 2 * cst ≤ 1 / 8)
    (hψ : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2) (hΩ : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ R / 2)
          (hKφR : Kφ ≤ R / 2)
    (hsite : ∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ Kφ ∧
          ‖T'.node 0 s‖ ≤ g.R₀ / 4)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j s‖ ≤ g.R₀ / 4) :
    ∀ s ∈ Icc 0 t₁, let z₀ := Evolution.historyOf T T' b k pn Te s
      |z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (k + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (k + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T b k pn Te)
            (sfRr0 T k pn) i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ Metric.ball (0 : R2) (sfRr0 T k pn i), 2 * cst ≤
            gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * cst ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖ := by
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have htimes : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hA.pl.times m hm).1
  have htIn' : ∀ m, m ≤ k + 1 → T'.pl.tIn m = T.pl.tIn m := fun m hm ↦ by
    change T'.pl.t (m - 1) = T.pl.t (m - 1); exact htimes (m - 1) (by omega)
  have htInle' : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ t₁ := fun m hm ↦ by
    have h1 := hreg.tIn_mono m (k + 1) hm le_rfl
    rw [show T'.pl.tIn (k + 1) = T'.pl.t (k + 1 - 1) from rfl,
        Nat.add_sub_cancel, htimes k le_rfl] at h1
    exact h1.trans hkt
  have htInle : ∀ m, m ≤ k + 1 → T.pl.tIn m ≤ t₁ := fun m hm ↦ by
    rw [← htIn' m hm]; exact htInle' m hm
  have htIn0 : T.pl.tIn 0 = 0 := by
    rw [← htIn' 0 (by omega), show T'.pl.tIn 0 = T'.pl.t (0 - 1) from rfl,
        show (0 : ℕ) - 1 = 0 from rfl]; exact hB'.t_zero
  have hsc : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2 ∧ |T'.pl.Om0 s| ≤ R / 2 ∧ |T'.basePhaseOff s| ≤
      R / 2 ∧ ‖T'.xc s‖ ≤ g.R₀ / 4 :=
    fun s hs ↦ ⟨hψ s hs, hΩ s hs, ((hsite s hs).2.1).trans hKφR, (hsite s hs).1⟩
  have hnode : ∀ s ∈ Icc 0 t₁, ∀ j : ℕ, j ≤ k + 1 →
      ‖T'.node j (max s (T.pl.tIn j))‖ ≤ g.R₀ / 4 := by
    intro s hs j hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [htIn0, max_eq_left hs.1]; exact (hsite s hs).2.2
    · exact hnodes j hpos hj _ ⟨by rw [htIn' j hj]; exact le_max_right _ _,
          max_le hs.2 (htInle j hj)⟩
  refine sfR_region_slit32_aux_half T T' k pn Te R cst (sfRr0 T k pn) (Icc 0 t₁) hsc hnode ?_
  intro s hs i
  have hs' : max s (T.pl.tIn (i.val + 1)) ≤ t₁ := max_le hs.2 (htInle _ (by omega))
  by_cases hi : i.val + 1 ≤ k
  · obtain ⟨hM, hr1, hsmall⟩ := hT1k (i.val + 1) (by omega) hi
    obtain ⟨Rwi, hRwi, hb⟩ :=
      sfR_kinT_aux_to_half_frozen T T' k pn Te Cr i hi t₁ ((hA.pl.params (i.val + 1) hi).1)
      (htIn' _ (by omega)) (hrecPDE _ (by omega) hi) hM CM hCM hr1 hsmall R cst
        (hRk _ (by omega) hi) hcst
    exact sfR_region_slit32_aux_half_of_witness T T' k pn Te R cst (sfRr0 T k pn) i t₁
      (by rw [ite_eq_left hi, (hA.pl.params (i.val + 1) hi).1]) (htIn' _ (by omega))
        Rwi hRwi hb s hs'
  · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by change i.val = k; omega)
    subst hieq
    have hkk : ¬ (k + 1 ≤ k) := by omega
    have hM : (T'.pl.P (k + 1)).M = ((if k + 1 ≤ k then T.pl.P (k + 1) else pn)).M := by
      rw [ite_eq_right hkk, hpnM]
    have htin : T'.pl.tIn (k + 1) = T.pl.tIn (k + 1) := htIn' _ le_rfl
    have hγL : pn.gammaStar ≤
        Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn)
          ⟨k, Nat.lt_succ_self k⟩ / 2 := by
      have hg : Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn)
          ⟨k, Nat.lt_succ_self k⟩ =
          |2 * (if k + 1 ≤ k then T.pl.P (k + 1) else pn).gammaStar| :=
        sfR_kin_s_for_2_aux_gammaL T k pn Te ⟨k, Nat.lt_succ_self k⟩
      rw [hg]
      simp only [ite_eq_right hkk]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := le_abs_self pn.gammaStar
      linarith
    have hr0 : sfRr0 T k pn ⟨k, Nat.lt_succ_self k⟩ = 8 * pn.gammaStar ^ 2 * pn.ell := by
      unfold sfRr0; simp only [ite_eq_right hkk]
    have hsq : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have hkin : ∀ t ∈ Icc (T.pl.tIn (k + 1)) t₁, ‖Rw.Xt t‖ ≤ R / 2 ∧
        (IsUnit (Rw.Phi t (T.pl.tIn (k + 1))) ∧
          ‖Rw.Phi t (T.pl.tIn (k + 1))‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn)
              ⟨k, Nat.lt_succ_self k⟩ / 2 ∧
          ‖Ring.inverse (Rw.Phi t (T.pl.tIn (k + 1)))‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn)
              ⟨k, Nat.lt_succ_self k⟩ / 2) ∧
        (IsUnit (Rw.Rtil t (T.pl.tIn (k + 1))) ∧ ‖Rw.Rtil t (T.pl.tIn (k + 1))‖ ≤ R / 2 ∧
          ‖Ring.inverse (Rw.Rtil t (T.pl.tIn (k + 1)))‖ ≤ R / 2) ∧
        (∀ x ∈ Metric.ball (0 : R2) (sfRr0 T k pn ⟨k, Nat.lt_succ_self k⟩),
          2 * cst ≤ gradSq (Rw.X t) x) ∧
        2 * cst ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
      intro t ht
      have ht' : t ∈ Icc (T'.pl.tIn (k + 1)) t₁ := by rw [htin]; exact ht
      obtain ⟨hX, ⟨hΦu, hΦf, hΦb⟩, ⟨hRu, -, hRf, hRb⟩, hnd, hlv⟩ := hlive t ht'
      rw [← htin]
      refine ⟨hX.trans (by linarith), ⟨hΦu, hΦf.trans hγL, hΦb.trans hγL⟩,
          ⟨hRu, hRf.trans (by linarith), hRb.trans (by linarith)⟩,
        fun x hx ↦ ?_, hcst.trans (hsq.trans hlv)⟩
      rw [hr0] at hx
      exact hcst.trans (hnd KX hKX0 hX hndL x hx)
    exact sfR_region_slit32_aux_half_of_witness T T' k pn Te R cst (sfRr0 T k pn)
        ⟨k, Nat.lt_succ_self k⟩ t₁ hM htin Rw hRw hkin s hs'

/-- The half-size region bounds of the history along a run, for layers whose recipe constants
satisfy the nondegeneracy bound `P² · 2 C_M P² · 8 γ*² ℓ ≤ 1/32`. -/
private theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_half_deg {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cr Cn : ℝ → ℝ) (T T' : TowerData g b.kapC Pr) (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams)
    (c : Tower.ControlMember Tower.flatScheme)
    (t₁ Te Λ' R cst KX Kφ : ℝ)
    (CM : ℕ → ℝ) (hCM : ∀ M, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
          (hreg : T'.RunRegular k t₁)
    (hB' : T'.BaseOKRing Cn b)
    (hrecPDE : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m t₁)
    (hT1k : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ (T.pl.P m).M ∧
          8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell ≤ 1 ∧
      (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
        (2 * CM (T.pl.P m).M * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
          (8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell)) ≤ 1 / 32)
    (hRk : ∀ m, 1 ≤ m → m ≤ k → 2 * (Real.exp 2 * sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β)) ≤ R)
    (ht₁ : t₁ = T.pl.t k) (hpnM : (T'.pl.P (k + 1)).M = pn.M) (hMn : 1 ≤ pn.M)
          (hγ1n : 1 ≤ pn.gammaStar)
    (hr1n : 8 * pn.gammaStar ^ 2 * pn.ell ≤ 1) (hKX2 : Real.sqrt 2 ≤ KX)
    (hKX0 : 0 ≤ KX) (hRK : 2 * KX ≤ R)
    (hndL : KX * (2 * CM pn.M * KX * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32)
    (hcst : 2 * cst ≤ 1 / 8)
    (hψ : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2) (hΩ : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ R / 2)
          (hKφR : Kφ ≤ R / 2)
    (hsite : ∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ Kφ ∧
          ‖T'.node 0 s‖ ≤ g.R₀ / 4)
    (hnodes : ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j s‖ ≤ g.R₀ / 4) :
    ∀ s ∈ Icc 0 t₁, let z₀ := Evolution.historyOf T T' b k pn Te s
      |z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (k + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (k + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T b k pn Te)
            (sfRr0 T k pn) i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ Metric.ball (0 : R2) (sfRr0 T k pn i), 2 * cst ≤
            gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * cst ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖ := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  have htin : T'.pl.tIn (k + 1) = t₁ := by
    change T'.pl.t (k + 1 - 1) = t₁; rw [Nat.add_sub_cancel, ht₁]; exact (hA.pl.times k le_rfl).1
  obtain ⟨R1, hR1kin, -⟩ := hreal (k + 1) (by omega) le_rfl
  have hmemB : T'.pl.tIn (k + 1) ∈ Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ :=
    ⟨le_rfl, htin.le⟩
  have hPhi1 : R1.Phi (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1)) = 1 := R1.flow.init _ hmemB
  have hRhat0 : R1.Rhat (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1)) = ContinuousLinearMap.id ℝ R2 :=
    R1.prop.init _ hmemB
  have himu0 : (T'.nbg (k + 1) t₁).imu (T'.pl.tIn (k + 1)) = 0 := by
    change ∫ s in T'.pl.tIn (k + 1)..T'.pl.tIn (k + 1), (T'.nbg (k + 1) t₁).mu s = 0
    rw [intervalIntegral.integral_same]
  have hRtil1 : R1.Rtil (T'.pl.tIn (k + 1)) (T'.pl.tIn (k + 1)) = 1 := by
    change _ = ContinuousLinearMap.id ℝ R2
    unfold Layer.NodeRecipeKin.Rtil
    rw [hRhat0, himu0, neg_zero, Real.exp_zero, base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one,
        ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_comp]
  have hXt0 : R1.Xt (T'.pl.tIn (k + 1)) =
      Layer.phaseDatum (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M := R1.phase.datum
  have hMn' : 1 ≤ (T'.pl.P (k + 1)).M := by rw [hpnM]; exact hMn
  obtain ⟨hdat, hlinv, hsd⟩ :=
    Tower.stepFacts_suppliers_aux_phaseDatum_facts (T'.nbg (k + 1) t₁).toBackground
        (T'.pl.P (k + 1)).M hMn'
  have hX1 : (T'.nbg (k + 1) t₁).toBackground.Xin = 1 := by
    change Tower.TowerData.entryXOf (k + 1) =
        1; unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hs2 : Real.sqrt (1 + (T'.nbg (k + 1) t₁).toBackground.Xin ^ 2) = Real.sqrt 2 := by
    rw [hX1]; norm_num
  rw [hs2] at hdat hsd
  have h1n : ‖(1 : R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  have hsq2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 :=
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans h12
  refine stepFacts_suppliers_frame_ring_s_pr_1_aux_half b K hK χ₀ hχ η Cr Cn T T' k pn c t₁ Te Λ' R
      cst KX 1 Kφ CM hCM hrun hreg
    hB' hrecPDE hT1k hRk hpnM R1 hR1kin (fun t ht ↦ ?_) hKX0 hRK (by linarith) hndL hcst hψ hΩ
      hKφR hsite hnodes
  have htt : t = T'.pl.tIn (k + 1) := le_antisymm (ht.2.trans htin.ge) ht.1
  subst htt
  rw [hPhi1, hRtil1, Ring.inverse_one, hXt0]
  refine ⟨hdat.trans hKX2, ⟨isUnit_one, h1n.trans hγ1n, h1n.trans hγ1n⟩,
      ⟨isUnit_one, rfl, h1n, h1n⟩,
    fun Xb hXb0 hXb hsm x hx ↦ ?_, by rw [hlinv, hsd]; exact hsq2⟩
  have hC := hCM (T'.pl.P (k + 1)).M
  have hg := sfR_kin_s_for_2_aux_gradSq_ball hMn' hC.1 hXb0 hC.2 hr1n (by rw [hpnM]; exact hsm)
    (Layer.phaseDatum (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M) hXb
      (by rw [hlinv, hsd]; exact hsq2) x hx
  have e : R1.X (T'.pl.tIn (k + 1)) =
      Analysis.Poly.eval (Layer.phaseDatum
        (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M) := by
    funext y; change Analysis.Poly.eval (R1.Xt (T'.pl.tIn (k + 1))) y = _; rw [hXt0]
  rw [e]; exact hg

/-- Along a run with stage records the normalised wave vectors of layers `k` and `k + 1` are at most
the read bounds `sfRXp`, `sfRXc` and at least `2^(-1/2)`. -/
private theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_covectors (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (t₁ Λ' : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hSR : T.StateRed Cn k)
    (hpns : (T'.pl.P (k + 1)).psi0 = pn.psi0) (hψn : 0 < pn.psi0) (hψn1 : pn.psi0 ≤ 1)
    (hMn : 1 ≤ (T'.pl.P (k + 1)).M)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧ ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖ ∧ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ‖T'.pl.xiN (k + 1) s‖ := by
  intro s hs
  obtain ⟨hA, -, -, hkt, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := id hrun
  have hP : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1
  have htk' : T'.pl.t k = T.pl.t k := (hA.pl.times k le_rfl).1
  have htInc : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have htInk : T'.pl.tIn k ≤ T.pl.t k := by
    change T'.pl.t (k - 1) ≤ T.pl.t k
    rw [(hA.pl.times (k - 1) (by omega)).1]
    exact sfR_book_aux_t_mono hSR (k - 1) k (by omega) le_rfl
  have hrec1 := hrec t₁ ⟨hkt, le_rfl⟩
  have hxi_eq :
      ∀ (m : ℕ) (_ : m ≠ 0) (τ : ℝ) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ)),
      T'.IsKinOnRing m τ R →
      ∀ u ∈ Icc (T'.pl.tIn m) τ, R.xiN u = T'.pl.xiN m u := by
    intro m hm τ R hKin u hu
    have hX : R.X u = T'.pl.X m u := funext (hKin.X_eq u hu)
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt u)
    have h0 : R.xiN u 0 = pd 0 (T'.pl.X m u) 0 := by rw [← hX]; exact h.1.symm
    have h1 : R.xiN u 1 = pd 1 (T'.pl.X m u) 0 := by rw [← hX]; exact h.2.symm
    rw [Tower.TowerData.xiN, ite_eq_right hm]
    ext i
    fin_cases i
    · simpa [e] using h0
    · simpa [e] using h1
  have hstk : T'.StagePDEAtRing Cr k t₁ := (hrec1.2.2.1 k hk le_rfl).1
  obtain ⟨Rk, hKink, -, Kck, hHk, -, -⟩ := hstk
  have hsk : s ∈ Icc (T'.pl.tIn k) t₁ := ⟨htInk.trans hs.1, hs.2⟩
  have hstr := hHk.stretch s hsk
  rw [hxi_eq k (by omega) t₁ Rk hKink s hsk] at hstr
  have hpar : ‖T'.pl.xiN k s‖ ≤ sfRXp T k := by
    change ‖T'.pl.xiN k s‖ ≤ 65 / 10 / (T.pl.P k).psi0
    rw [← hP]
    have e : (6.5 : ℝ) / (T'.pl.P k).psi0 = 65 / 10 / (T'.pl.P k).psi0 := by norm_num
    rw [← e]; exact hstr.2
  suffices hch : ‖T'.pl.xiN (k + 1) s‖ ≤ 65 / 10 / pn.psi0 ∧ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ‖T'.pl.xiN (k + 1) s‖ from
    ⟨hch.1, hpar, hstr.1, hch.2⟩
  by_cases htk : T.pl.t k < t₁
  · have hsc : s ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨by rw [htInc]; exact hs.1, hs.2⟩
    have h := sfR_rec_aux_childStretch K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrec1 htk s hsc
    rw [hpns] at h
    have e : (6.5 : ℝ) / pn.psi0 = 65 / 10 / pn.psi0 := by norm_num
    rw [← e]; exact ⟨h.2, h.1⟩
  · have ht1 : t₁ = T.pl.t k := le_antisymm (not_lt.mp htk) hkt
    have hsk' : s = T.pl.t k := le_antisymm (ht1 ▸ hs.2) hs.1
    obtain ⟨R1, hKin1, -⟩ := hreal (k + 1) (by omega) le_rfl
    have hmem : T.pl.t k ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨htInc.le, hkt⟩
    have hx := hxi_eq (k + 1) (by omega) t₁ R1 hKin1 (T.pl.t k) hmem
    have hinit : R1.xiN (T.pl.t k) = (T'.nbg (k + 1) t₁).toBackground.seedDir := by
      have h := BoussinesqBlowup.Layer.xiN_tIn_eq_seedDir (T'.nbg (k + 1) t₁).toBackground
          (T'.pl.P (k + 1)).M
          hMn R1.Xt R1.phase
      have e1 : (T'.nbg (k + 1) t₁).toBackground.tIn = T'.pl.tIn (k + 1) := rfl
      rw [e1, htInc] at h
      exact h
    obtain ⟨-, -, hsd⟩ := Tower.stepFacts_suppliers_aux_phaseDatum_facts
        (T'.nbg (k + 1) t₁).toBackground (T'.pl.P (k + 1)).M hMn
    have hX1 : (T'.nbg (k + 1) t₁).toBackground.Xin = 1 := by
      change Tower.TowerData.entryXOf (k + 1) =
          1; unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
    rw [hX1] at hsd
    rw [hsk', ← hx, hinit, hsd, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    have h2 : Real.sqrt 2 ≤ 2 := by norm_num
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
    refine ⟨?_, (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans h12⟩
    rw [le_div_iff₀ hψn]
    nlinarith [Real.sqrt_nonneg 2]

/-- Denominator bound along a run: every state within `r` of the history satisfies
`|∂_C Ψ · Ċ₁| ≤ 1/4` for all phase data in the box of the stage. -/
private theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_den (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams) (Cn : ℝ → ℝ) (hSR : T.StateRed Cn k) (hκ : 0 < κc) (hψn : 0 < pn.psi0)
    (KD : ℝ) (hKD : 1 ≤ KD)
    (Dlo Dhi Te : ℝ) (hDlo : Tower.flatScheme.u0 ≤ Dlo)
    (hDhi : Dhi ≤ Tower.flatScheme.Dhi) (hTe : 0 ≤ Te)
    (hϖlo : 0 < sfRVarpiLo T k pn)
    (t₁ ρrel r Kφ : ℝ)
    (hρden : ρrel ≤ sfRcDen g b * sfRDenFloor T k pn KD)
    (hrden : r ≤ sfRcDen g b * sfRDenFloor T k pn KD)
    (hsite : ∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ Kφ ∧
      ‖T'.node 0 s‖ ≤ g.R₀ / 4)
    (hrel : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) s‖ ≤ ρrel ∧ ‖T'.node k s - T'.xc s‖ ≤ ρrel)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
      ∀ pd : Evolution.Tower.PhaseData,
      pd.InBox (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te) → ∀ u : ℝ,
        |Evolution.Tower.dPsiC pd u (Evolution.clampC (Evolution.frameOf T b k pn Te) pd z) *
          Evolution.Cdot1 (Evolution.frameOf T b k pn Te) pd.psi0 pd.levFloor z| ≤ 1 / 4 := by
  have htk0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have htkk : T.pl.tIn k ≤ T.pl.t k := by
    change T.pl.t (k - 1) ≤ T.pl.t k; exact sfR_book_aux_t_mono hSR (k - 1) k (by omega) le_rfl
  have htk1 : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hψk : 0 < (T.pl.P k).psi0 := sfR_book_aux_psi0_prefix_pos hSR hκ k hk le_rfl
  have hXc : 0 ≤ sfRXc pn := by unfold sfRXc; positivity
  have hXp : 0 ≤ sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  have hbox := stepFacts_suppliers_frame_ring_s_nr_2_aux_boxOK' hk hSR hκ pn hψn KD hKD hDlo
      hϖlo Dhi Te hTe
  have hpsiHi : (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).psiHi ≤ 1 := by
    change T.pl.steerSched (k + 1) * (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^
        (-(1 / 3 : ℝ)) ≤ 1
    exact (sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num)
  have hBd : ∀ pd : Evolution.Tower.PhaseData,
      pd.InBox (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te) → ∀ u : ℝ,
      ∀ C ∈ Icc (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).Cfloor
        (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).Chi,
          |Evolution.Tower.dPsiC pd u C| ≤ sfRBd T k pn KD :=
    fun pd hpd u C hC ↦ stepFacts_suppliers_frame_ring_s_nr_2_aux_dPsiC_bound hk hSR hκ pn hψn KD
      hKD hDlo hϖlo Dhi Te hDhi hTe
      pd hpd u C hC
  have hρ' : ρrel ≤ sfRcDen g b * min (sfRLev pn) 1 ^ 2 /
      ((1 + sfRXc pn) ^ 2 * (1 + sfRXp T k) ^ 2 * (1 + sfRLev pn) *
        (1 + max (sfRBd T k pn KD) 0)) := by
    rw [mul_div_assoc]; exact hρden
  have hr' : r ≤ sfRcDen g b * min (sfRLev pn) 1 ^ 2 /
      ((1 + sfRXc pn) ^ 2 * (1 + sfRXp T k) ^ 2 * (1 + sfRLev pn) *
        (1 + max (sfRBd T k pn KD) 0)) := by
    rw [mul_div_assoc]; exact hrden
  have hcarr : ∀ s ∈ Icc (T.pl.t k) t₁,
      ‖(Evolution.historyOf T T' b k pn Te s).2.2.2.2.1
        (Fin.last ((Evolution.frameOf T b k pn Te).k + 1)) -
        (Evolution.historyOf T T' b k pn Te s).2.2.2.1‖ ≤ ρrel ∧
      ‖(Evolution.historyOf T T' b k pn Te s).2.2.2.2.1
        (Fin.last (Evolution.frameOf T b k pn Te).k).castSucc -
        (Evolution.historyOf T T' b k pn Te s).2.2.2.1‖ ≤ ρrel ∧
      ‖(Evolution.historyOf T T' b k pn Te s).2.2.2.1‖ ≤ g.R₀ / 4 ∧
      ‖Evolution.childXi (Evolution.frameOf T b k pn Te) (Evolution.historyOf T T' b k pn Te s)‖ ≤
        sfRXc pn ∧
      ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) (Evolution.historyOf T T' b k pn Te s)‖ ≤
        sfRXp T k := by
    intro s hs
    have hs0 : s ∈ Icc 0 t₁ := ⟨htk0.trans hs.1, hs.2⟩
    have h1s : T.pl.tIn (k + 1) ≤ s := by rw [htk1]; exact hs.1
    have hks : T.pl.tIn k ≤ s := htkk.trans hs.1
    obtain ⟨hcX, hpX, -, -⟩ := Evolution.historyOf_reads T T' b k pn Te s h1s hks
    obtain ⟨hc1, hc2, -⟩ := hcov s hs
    refine ⟨?_, ?_, ?_, by rw [hcX]; exact hc1, by rw [hpX]; exact hc2⟩
    · change ‖T'.node (k + 1) (max s (T.pl.tIn (k + 1))) - T'.xc s‖ ≤ ρrel
      rw [max_eq_left h1s]; exact (hrel s hs).1
    · change ‖T'.node k (max s (T.pl.tIn k)) - T'.xc s‖ ≤ ρrel
      rw [max_eq_left hks]; exact (hrel s hs).2
    · change ‖T'.xc s‖ ≤ g.R₀ / 4
      exact (hsite s hs0).1
  intro s hs z hz pd hpd u
  exact (Classical.choose_spec (denEpsK_exists g b)).2 k (sfRLev pn) hlev (sfRBd T k pn KD)
      (sfRXc pn) (sfRXp T k) hXc hXp
    (Evolution.frameOf T b k pn Te) rfl rfl
      (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te) hbox hpsiHi rfl hBd
    (Evolution.historyOf T T' b k pn Te) (Icc (T.pl.t k) t₁) ρrel r hρ' hr' hcarr s hs z hz pd hpd u

/-- Rate margin along a run: every state within `r` of the history has rate weight `sigW > 3/4`. -/
private theorem stepFacts_suppliers_frame_ring_s_pr_1_aux_sigW (b : RingBaseParams g)
    (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (pn : LayerParams) (Cn : ℝ → ℝ) (hSR : T.StateRed Cn k) (Te t₁ ρrel r Kφ : ℝ)
    (hρσ : ρrel ≤ sfRcSig g b * sfRSigFloor)
    (hrσ : r ≤ min (sfRcSig g b * sfRSigFloor) ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4))
    (hsite : ∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ Kφ ∧
      ‖T'.node 0 s‖ ≤ g.R₀ / 4)
    (hrel : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) s‖ ≤ ρrel ∧ ‖T'.node k s - T'.xc s‖ ≤ ρrel)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r, 3 / 4 <
      Evolution.sigW (Evolution.frameOf T b k pn Te) z := by
  have htk0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have htkk : T.pl.tIn k ≤ T.pl.t k := by
    change T.pl.t (k - 1) ≤ T.pl.t k; exact sfR_book_aux_t_mono hSR (k - 1) k (by omega) le_rfl
  have htk1 : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hcP : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hρ : ρrel ≤ sfRcSig g b := by
    have h := hρσ; rwa [show sfRSigFloor = (1 : ℝ) from rfl, mul_one] at h
  have hr : r ≤ min (sfRcSig g b) ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) := by
    have h := hrσ; rwa [show sfRSigFloor = (1 : ℝ) from rfl, mul_one] at h
  have hcarr : ∀ s ∈ Icc (T.pl.t k) t₁,
      ‖(Evolution.historyOf T T' b k pn Te s).2.2.2.2.1
        (Fin.last (Evolution.frameOf T b k pn Te).k).castSucc -
        (Evolution.historyOf T T' b k pn Te s).2.2.2.1‖ ≤ ρrel ∧
      ‖(Evolution.historyOf T T' b k pn Te s).2.2.2.1‖ ≤ g.R₀ / 4 ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ‖Evolution.parentXi (Evolution.frameOf T b k pn Te)
          (Evolution.historyOf T T' b k pn Te s)‖ := by
    intro s hs
    have hs0 : s ∈ Icc 0 t₁ := ⟨htk0.trans hs.1, hs.2⟩
    have h1s : T.pl.tIn (k + 1) ≤ s := by rw [htk1]; exact hs.1
    have hks : T.pl.tIn k ≤ s := htkk.trans hs.1
    obtain ⟨-, hpX, -, -⟩ := Evolution.historyOf_reads T T' b k pn Te s h1s hks
    refine ⟨?_, ?_, by rw [hpX]; exact (hcov s hs).2.2⟩
    · change ‖T'.node k (max s (T.pl.tIn k)) - T'.xc s‖ ≤ ρrel
      rw [max_eq_left hks]; exact (hrel s hs).2
    · change ‖T'.xc s‖ ≤ g.R₀ / 4
      exact (hsite s hs0).1
  intro s hs z hz
  exact (Classical.choose_spec (sigWK_margin_slit32_aux_main g b)).2 k ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
      hcP (Evolution.frameOf T b k pn Te) rfl rfl
    (Evolution.historyOf T T' b k pn Te) (Icc (T.pl.t k) t₁) ρrel r hρ hr hcarr s hs z hz

/-- Live kinematic bounds for the child layer along the run: every time has a kinematic recipe with
the jet bound `sfRKX`, propagators bounded by `γ*` and `γ_R`, the gradient floor `1/8` under the
nondegeneracy bound, and linear part at least `2^(-1/2)`. -/
private theorem stepFacts_suppliers_frame_ring_s_ba_1_aux_live {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cr Cn Cε En : ℝ → ℝ) {T T' : TowerData g b.kapC Pr} (k : ℕ) (pn : LayerParams)
    (KJ Tlen : ℝ) (CM : ℕ → ℝ) (Kμ : ℝ) (AflatMax : ℝ) (hκ : 0 < b.kapC) (γR : ℝ)
    (hkinR : ∀ (T T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
      (pn' : LayerParams) (t₁ Λ' : ℝ),
      T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' k c pn'.β Λ' pn'.aPrev t₁ →
      T'.RunRegular k t₁ →
      (T'.pl.P (k + 1)).M = pn.M → T'.pl.tIn (k + 1) = T.pl.t k → 0 ≤ T.pl.t k → T.pl.t k < t₁ →
      t₁ ≤ T.pl.t k + Tlen →
      (∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧ ∀ (q : Fin 2) (a b' : ℕ),
        a + b' ≤ pn.M →
          ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
          |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ) →
      |(T'.nbg (k + 1) t₁).sigma b.kapC| ≤ Real.sqrt (b.kapC * AflatMax) →
          (∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G t‖ ≤ AflatMax) →
      1 ≤ (T'.nbg (k + 1) t₁).Aflat →
          (∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * b.kapC) →
      (∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu t| ≤ Kμ ∧ |(T'.nbg (k + 1) t₁).imu t| ≤
          Kμ * (t₁ - T.pl.t k)) →
      ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁) →
      (∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖ ∧
          ‖T'.pl.xiN (k + 1) s‖ ≤ 6.5 / T'.pl.psi0 (k + 1)) →
      (∀ s ∈ Icc (T.pl.t k) t₁, ∀ t ∈ Icc (T.pl.t k) t₁, ‖T'.pl.Phi (k + 1) t s‖ ≤ pn'.gammaStar) →
      (T'.pl.P (k + 1)).gammaStar = pn'.gammaStar → 8 * pn'.gammaStar ^ 2 * pn'.ell ≤ 1 →
      ∃ Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁),
          T'.IsKinOnRing (k + 1) t₁ Rw ∧
        (∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ sfRKD KJ ∧
          (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0) ∧
        ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁,
          ‖Rw.Xt t‖ ≤ sfRKX pn.M KJ Tlen ∧
          (IsUnit (Rw.Phi t (T'.pl.tIn (k + 1))) ∧ ‖Rw.Phi t (T'.pl.tIn (k + 1))‖ ≤ pn'.gammaStar ∧
            ‖Ring.inverse (Rw.Phi t (T'.pl.tIn (k + 1)))‖ ≤ pn'.gammaStar) ∧
          (IsUnit (Rw.Rtil t (T'.pl.tIn (k + 1))) ∧ Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1))) =
            Rw.Rtil (T'.pl.tIn (k + 1)) t ∧
            ‖Rw.Rtil t (T'.pl.tIn (k + 1))‖ ≤ γR ∧
            ‖Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1)))‖ ≤ γR) ∧
          (∀ Xb : ℝ, 0 ≤ Xb → ‖Rw.Xt t‖ ≤ Xb →
            Xb * (2 * CM pn.M * Xb * (8 * pn'.gammaStar ^ 2 * pn'.ell)) ≤ 1 / 32 →
            ∀ x ∈ ball (0 : R2) (8 * pn'.gammaStar ^ 2 * pn'.ell), 1 / 8 ≤
              Layer.gradSq (Rw.X t) x) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖)
    {c : Tower.ControlMember Tower.flatScheme} {t₁ Λ' : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
          (hreg : T'.RunRegular k t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' }) (htInk : T'.pl.tIn (k + 1) = T.pl.t k)
          (ht0 : 0 ≤ T.pl.t k) (hlt : T.pl.t k < t₁)
    (ht1T : t₁ ≤ T.pl.t k + Tlen)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cr Cε
          En T T' k s ∧ StageCarried Cn T T' k s)
    (hjet : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ pn.M →
      ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
      |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ)
    (hμ : T.pl.t k < t₁ → (∀ s ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu s| ≤ Kμ ∧
          |(T'.nbg (k + 1) t₁).imu s| ≤ Kμ * (t₁ - T.pl.t k)) ∧
      ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁))
    (hG : T.pl.t k < t₁ → ∀ s ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G s‖ ≤ AflatMax)
    (hAflat : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧ (T'.nbg n t₁).Aflat ≤ AflatMax)
    (hκC : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * b.kapC)
    (hT1 : 8 * pn.gammaStar ^ 2 * pn.ell ≤ 1) :
      ∃ Rw : Layer.NodeRecipeKin b.kapC (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁),
          T'.IsKinOnRing (k + 1) t₁ Rw ∧
        (∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ sfRKD KJ ∧
          (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0) ∧
        ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁,
          ‖Rw.Xt t‖ ≤ sfRKX pn.M KJ Tlen ∧
          (IsUnit (Rw.Phi t (T'.pl.tIn (k + 1))) ∧ ‖Rw.Phi t (T'.pl.tIn (k + 1))‖ ≤ pn.gammaStar ∧
            ‖Ring.inverse (Rw.Phi t (T'.pl.tIn (k + 1)))‖ ≤ pn.gammaStar) ∧
          (IsUnit (Rw.Rtil t (T'.pl.tIn (k + 1))) ∧ Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1))) =
            Rw.Rtil (T'.pl.tIn (k + 1)) t ∧
            ‖Rw.Rtil t (T'.pl.tIn (k + 1))‖ ≤ γR ∧
            ‖Ring.inverse (Rw.Rtil t (T'.pl.tIn (k + 1)))‖ ≤ γR) ∧
          (∀ Xb : ℝ, 0 ≤ Xb → ‖Rw.Xt t‖ ≤ Xb →
            Xb * (2 * CM pn.M * Xb * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32 →
            ∀ x ∈ ball (0 : R2) (8 * pn.gammaStar ^ 2 * pn.ell), 1 / 8 ≤ Layer.gradSq (Rw.X t) x) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  have hM : (T'.pl.P (k + 1)).M = pn.M := by rw [hP]; rfl
  have hγ : (T'.pl.P (k + 1)).gammaStar = pn.gammaStar := by rw [hP]; rfl
  obtain ⟨hrecs, -⟩ := hrec t₁ ⟨hlt.le, le_rfl⟩
  have hwin : ∀ s ∈ Icc (T.pl.t k) t₁,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖ ∧ ‖T'.pl.xiN (k + 1) s‖ ≤
        6.5 / T'.pl.psi0 (k + 1) := by
    intro s hs
    exact sfR_rec_aux_childStretch K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrecs hlt s
        (by rw [htInk]; exact hs)
  have hdef : ∀ s ∈ Icc (T.pl.t k) t₁, ∀ t ∈ Icc (T.pl.t k) t₁, ‖T'.pl.Phi (k + 1) t s‖ ≤
      pn.gammaStar := by
    have h7 : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).layerPropOn T' Cr k t₁ :=
      hrecs.2.2.2.2.2.2.1 hlt
    obtain ⟨R, hKin, -, Kc, hH, -, -⟩ := h7.1
    intro s hs t ht
    have hs' : s ∈ Icc (T'.pl.tIn (k + 1)) t₁ := by rw [htInk]; exact hs
    have ht' : t ∈ Icc (T'.pl.tIn (k + 1)) t₁ := by rw [htInk]; exact ht
    rw [← hKin.Phi_eq s hs' t ht', ← hγ]
    exact hH.deform s hs' t ht'
  have hA := hAflat (k + 1) (by omega) le_rfl
  have hσ : |(T'.nbg (k + 1) t₁).sigma b.kapC| ≤ Real.sqrt (b.kapC * AflatMax) := by
    change |Real.sqrt (b.kapC * (T'.nbg (k + 1) t₁).Aflat)| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA.2 hκ.le)
  obtain ⟨hμ1, hμc⟩ := hμ hlt
  exact hkinR T T' c pn t₁ Λ' hrun hreg hM htInk ht0 hlt ht1T (hjet hlt) hσ (hG hlt) hA.1 (hκC hlt)
      hμ1 hμc hwin hdef hγ hT1

/-- The step facts in the frame of the stage. There are a denominator floor, a rate floor and a
uniform family of step constants such that every regular partial run of a control in the range,
inside the horizon, with nodes near the centre, small stretching, bounded gradients, `|κ_C| ≤ 2κ_c`
and room before the era, satisfies the frame step facts, and the full step facts when its gain is
the nominal one. -/
theorem stepFacts_suppliers_frame_ring {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cr Cn Cε En : ℝ → ℝ)
    (b : RingBaseParams g) (hκb : b.kapC = κc)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams)
    (hpnM : 1 ≤ pn.M)
    (Dlo Dhi : ℝ) (hDlo : Tower.flatScheme.u0 ≤ Dlo) (hDhi : Dhi ≤ Tower.flatScheme.Dhi)
    (CM : ℕ → ℝ) (hCM : ∀ M, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2),
      ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (KJ Tlen : ℝ) (hKJ : 0 ≤ KJ) (hTlen : 0 ≤ Tlen) :
    ∀ (Kμ : ℝ), 0 ≤ Kμ → ∀ (Kφ : ℝ), 0 ≤ Kφ → Kφ ≤ 1 →
    ∀ (T : TowerData g κc Pr), T.BaseOKRing Cn b →
          T.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k →
    ∀ (KD : ℝ), 1 ≤ KD →
      0 ≤ T.pl.t k → (∀ m, m ≤ k + 1 → T.pl.tIn (min m k) ≤ T.pl.t k) → 0 < sfRVarpiLo T k pn →
          0 < (T.pl.P k).psi0 → 0 < pn.psi0 →
      pn.steer = T.pl.steerSched (k + 1) →
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
          pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) →
      (∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k) →
      (∀ m, 1 ≤ m → m ≤ k → 1 ≤ (T.pl.P m).M ∧ 8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell ≤ 1 ∧
        (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
          (2 * CM (T.pl.P m).M * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
            (8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell)) ≤ 1 / 32) →
      (8 * pn.gammaStar ^ 2 * pn.ell ≤ 1 ∧
        pn.gauge (Cr pn.β) ^ 2 * (2 * CM pn.M * pn.gauge (Cr pn.β) ^ 2 *
          (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32) →
      (∀ m, 1 ≤ m → m ≤ k → (2 * (T.pl.P m).gammaStar) * (T.pl.P m).ell ≤ g.R₀ / 2) →
          (2 * pn.gammaStar) * pn.ell ≤ g.R₀ / 2 →
      (∀ m, 1 ≤ m → m ≤ k → (T.pl.P m).psi0 ≤ 1 / 100) →
      ∀ (Xjet : ℝ), Real.sqrt 2 ≤ Xjet →
          Xjet * (2 * CM pn.M * Xjet * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32 →
      ∀ (AflatMax : ℝ), 1 ≤ AflatMax →
    ∃ ρden : ℝ, sfRcDen g b * sfRDenFloor T k pn KD ≤ ρden ∧
          ∃ ρσ : ℝ, sfRcSig g b * sfRSigFloor ≤ ρσ ∧
    ∃ ΓOf : ℝ → Evolution.StepConsts k, StepConstsUniformR k ΓOf ∧
      ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr)
          (t₁ Te ρrel Λ' : ℝ), ρrel ≤
          min ρden ρσ → Dlo ≤ c.D → c.D ≤ Dhi →
        T.pl.t k ≤ t₁ → t₁ ≤ T.pl.t k + Tlen →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        T'.pl.P (k + 1) = { pn with Λ := Λ' } → T'.pl.tIn (k + 1) = T.pl.t k →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.slow k t₁ ≤ sv + c.D + 1 / 20) →
        (T'.pl.manStart (k + 1) ≤ t₁ → sfRVarpiLo T k pn ≤ T'.pl.varpiS k ∧
          T'.pl.varpiS k ≤ sfRVarpiHi T k pn) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ KD) →
        (∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg k t₁).D t‖ ≤ KD ∧
          DifferentiableAt ℝ ((T'.nbg k t₁).U t) 0) →
        (∀ t ∈ Icc (T'.pl.tIn k) t₁, (T'.nbg k t₁).U t 0 = 0) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
          ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ pn.M →
          ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
          |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ) →
        (T.pl.t k < t₁ → (T'.pl.P (k + 1)).gauge (Cr pn.β) ^ 2 ≤ Xjet) →
        (∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ Kφ ∧
              ‖T'.node 0 s‖ ≤ g.R₀ / 4) →
        (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j s‖ ≤ g.R₀ / 4) →
        (∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) s‖ ≤ ρrel ∧ ‖T'.node k s - T'.xc s‖ ≤ ρrel) →
        (T.pl.t k < t₁ → (∀ s ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu s| ≤ Kμ ∧
              |(T'.nbg (k + 1) t₁).imu s| ≤ Kμ * (t₁ - T.pl.t k)) ∧
          ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁)) →
        (T.pl.t k < t₁ → ∀ s ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G s‖ ≤ AflatMax) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        (∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧ (T'.nbg n t₁).Aflat ≤ AflatMax) →
        t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          (Λ' = pn.Λ → Evolution.StepFacts K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) := by
  intro Kμ hKμ Kφ _ hKφ1 T hB hS KD hKD ht0 htIn hϖlo hψk hψn hpns hpa hms hT1 hT1n hT2 hT2n hψcap
      Xjet hXjet2 hXjetSmall AflatMax hAfl
  classical
  subst hκb
  have hSR : T.StateRed Cn k := hS.1
  have hκ : 0 < b.kapC := sfR_book_aux_kappa_pos hSR
  have hkinL := sfR_kin_live_ring (κc := b.kapC)
      (Pr := Pr) b K hK χ₀ hχ η k hk pn.M hpnM KJ Tlen hKJ hTlen CM
    (fun M ↦ (hCM M).1) (fun M ↦ (hCM M).2)
  obtain ⟨KX, hKXdef⟩ : ∃ x : ℝ, x = Xjet := ⟨_, rfl⟩
  have hKX2 : Real.sqrt 2 ≤ KX := by rw [hKXdef]; exact hXjet2
  have hKX1 : 1 ≤ KX := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
    exact h1.trans hKX2
  obtain ⟨_, _⟩ : ∃ x : ℝ, x = Real.sqrt (b.kapC * AflatMax) := ⟨_, rfl⟩
  have hAfl0 : 0 ≤ AflatMax := zero_le_one.trans hAfl
  obtain ⟨γR, hγR1, hkinR⟩ :=
    hkinL Kμ hKμ (Real.sqrt (b.kapC * AflatMax)) AflatMax (2 * b.kapC) (Real.sqrt_nonneg _) hAfl0
        (by positivity) hκ
  obtain ⟨Rk, hRk⟩ : ∃ x : ℝ, x = ∑ m ∈ Finset.range (k + 1),
      |sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β)| := ⟨_, rfl⟩
  obtain ⟨γRt, hγRt⟩ : ∃ x : ℝ, x = Real.exp (Kμ * Tlen) * γR * Real.exp (Kμ * Tlen) := ⟨_, rfl⟩
  obtain ⟨Xψ, hXψ⟩ : ∃ x : ℝ, x =
      1 / 4 + (∑ j ∈ Finset.Icc 1 k,
        2 * (T.pl.steerSched j * T.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ)))) + Tlen / 2 := ⟨_, rfl⟩
  obtain ⟨XΩ, hXΩ⟩ : ∃ x : ℝ, x = 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0) +
      b.kapC * T.pl.base.A0 * Tlen := ⟨_, rfl⟩
  obtain ⟨Bψ, hBψ⟩ : ∃ x : ℝ, x = |Xψ| + |XΩ| := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ x : ℝ, x =
      2 * max (max (2 * Real.exp 2 * Rk) (max KX γRt)) (max AflatMax (max Bψ 3)) := ⟨_, rfl⟩
  have hR3 : 3 ≤ R := by
    rw [hRdef]
    have h := le_max_right Bψ 3
    have h2 := le_max_right AflatMax (max Bψ 3)
    have h3 := le_max_right (max (2 * Real.exp 2 * Rk) (max KX γRt)) (max AflatMax (max Bψ 3))
    linarith only [h, h2, h3]
  have hR1 : 1 ≤ R := by linarith only [hR3]
  have hR0 : 0 ≤ R := by linarith only [hR3]
  have hRpos : 0 < R := by linarith only [hR3]
  obtain ⟨γs, hγs⟩ : ∃ x : ℝ, x = pn.gammaStar + ∑ m ∈ Finset.range (k + 1),
      |(T.pl.P m).gammaStar| := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ x : ℝ, x = 2 * γs + 1 := ⟨_, rfl⟩
  obtain ⟨cst, hcst⟩ : ∃ x : ℝ, x = (1 : ℝ) / 16 := ⟨_, rfl⟩
  have hcst0 : 0 < cst := by rw [hcst]; norm_num
  set r₀ : Fin (k + 1) → ℝ := sfRr0 T k pn
  set box : ℝ → Evolution.Tower.PhaseBox := fun Te ↦
    sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te
  set F : ℝ → Evolution.Frame g := fun Te ↦ Evolution.frameOf T b k pn Te
  refine ⟨sfRcDen g b * sfRDenFloor T k pn KD, le_rfl, sfRcSig g b * sfRSigFloor, le_rfl, ?_⟩
  have hψk' : ∀ m, 1 ≤ m → m ≤ k → 0 < (T.pl.P m).psi0 :=
    fun m hm1 hmk ↦ sfR_book_aux_psi0_prefix_pos hSR hκ m hm1 hmk
  have hγ1n : 1 ≤ 2 * pn.gammaStar :=
    (stepFacts_suppliers_frame_ring_s_nr_2_aux_gammaStar_child hk hSR hκ pn hpns hpa).2.2.2
  have hγ1k : ∀ m, 1 ≤ m → m ≤ k → 1 ≤ 2 * (T.pl.P m).gammaStar := fun m hm1 hmk ↦
    (stepFacts_suppliers_frame_ring_s_nr_2_aux_gammaStar_prefix hSR hκ m hm1 hmk).2.2
      ((hψcap m hm1 hmk).trans (by norm_num))
  have hS0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), |(T.pl.P m).gammaStar| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hγs1 : pn.gammaStar ≤ γs := by rw [hγs]; linarith only [hS0]
  have hγn : 2 * pn.gammaStar ≤ γ := by rw [hγdef]; linarith only [hγs1]
  have hγk : ∀ m, 1 ≤ m → m ≤ k → 2 * (T.pl.P m).gammaStar ≤ γ := by
    intro m _ hmk
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hle : |(T.pl.P m).gammaStar| ≤ ∑ m ∈ Finset.range (k + 1), |(T.pl.P m).gammaStar| :=
      Finset.single_le_sum (fun m _ ↦ abs_nonneg ((T.pl.P m).gammaStar)) hmem
    have h0 : 0 ≤ pn.gammaStar := by linarith only [hγ1n]
    have h1 := le_abs_self ((T.pl.P m).gammaStar)
    rw [hγdef, hγs]; linarith only [hle, h0, h1]
  have hγ1 : 1 ≤ γ := by linarith only [hγn, hγ1n]
  have hFOK : ∀ Te, T.pl.t k ≤ Te →
      (∀ i : Fin (k + 1), Evolution.γL (F Te) r₀ i =
        2 * (if i.val + 1 ≤ k then T.pl.P (i.val + 1) else pn).gammaStar) ∧
      Evolution.FrameOK (F Te) b.kapC Te R γ cst r₀ := fun Te hTe ↦
    stepFacts_suppliers_frame_ring_s_pr_1_aux_frameOK b T k pn hSR hκ Te R γ cst hR0 hcst0 hTe
      hγn hγk hγ1n hγ1k hψn hψk'
      hT1n.1 (fun m h1 h2 ↦ (hT1 m h1 h2).2.1) hT2n hT2
  have hγL : ∀ Te, ∀ i : Fin (k + 1), Evolution.γL (F Te) r₀ i ≤ γ ∧
      0 < Evolution.γL (F Te) r₀ i := by
    intro Te i
    have h := (hFOK (max Te (T.pl.t k)) (le_max_right _ _)).1 i
    have e : Evolution.γL (F Te) r₀ i = Evolution.γL (F (max Te (T.pl.t k))) r₀ i := rfl
    rw [e, h]
    refine ⟨?_, ?_⟩
    · split_ifs with hi
      · exact hγk _ (by omega) hi
      · exact hγn
    · split_ifs with hi
      · have := hγ1k _ (by omega) hi; linarith only [this]
      · linarith only [hγ1n]
  obtain ⟨ρm, hρm0, hρm⟩ := sfR_region_slit32_aux_margin (F 0) r₀ hRpos hcst0 (fun i ↦ (hγL 0 i).2)
  have hclamp : ∀ Te : ℝ, ∃ RJ ρ' : ℝ, 0 < ρ' ∧ 0 ≤ RJ - ρ' ∧ (T.pl.t k ≤ Te →
      ∀ (T' : Tower.TowerData g b.kapC Pr) (t₁ : ℝ), 0 ≤ T.pl.t k → T.pl.t k ≤ t₁ → t₁ ≤ Te →
        (∀ n, n ≤ k + 1 → (F Te).tIn n ≤ T.pl.t k) →
        ContinuousOn (Evolution.historyOf T T' b k pn Te) (Icc 0 t₁) →
        (∀ s ∈ Icc 0 t₁, Evolution.historyOf T T' b k pn Te s ∈
          Evolution.Region (F Te) R γ cst r₀) →
        Evolution.HistOK (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
          (Evolution.historyOf T T' b k pn Te)
          (Evolution.rateHist T') t₁ R →
        ContinuousOn (Evolution.rateHist T') (Icc 0 t₁) →
        (∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 3) →
        (∀ s ∈ Icc (T.pl.t k) t₁, ∀ i : Fin (k + 1),
          ‖Evolution.siteGrads (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
            (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T') s i‖ ≤ RJ - ρ' ∧
          ‖Evolution.nodeGrads (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
            (Evolution.historyOf T T' b k pn Te) (Evolution.rateHist T') s i‖ ≤ RJ - ρ') ∧
        (∀ (s₀ T₁ : ℝ) (h Z : ℝ → Evolution.E (F Te)) (υh υ : ℝ → ℝ), 0 ≤ s₀ → s₀ ≤ T₁ → T₁ ≤ Te →
          ContinuousOn h (Icc 0 s₀) → (∀ s ∈ Icc 0 s₀, h s ∈ Evolution.Region (F Te) R γ cst r₀) →
          Evolution.HistOK (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ) h υh s₀ R →
          Kit.VolterraAdm 0 s₀ T₁ h (Evolution.Region (F Te) R γ cst r₀) Z →
          ContinuousOn υ (Icc 0 T₁) → (∀ s ∈ Icc 0 s₀, υ s = υh s) → (∀ s ∈ Icc 0 T₁, |υ s| ≤ 3) →
          ∀ i : Fin (k + 1), ∀ t ∈ Icc s₀ T₁,
            ‖Evolution.siteGrads (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ)
              Z υ t i‖ < RJ ∧
            ‖Evolution.nodeGrads (F Te) K Pr b.kapC (Evolution.recipeOps g Pr b.kapC χ₀ hχ) Z υ t
              i‖ < RJ)) := by
    intro Te
    by_cases hTe : T.pl.t k ≤ Te
    · obtain ⟨RJ, ρ', h1, h2, h3⟩ := sfR_clamp K hK χ₀ hχ T b k pn Te R γ cst 3 r₀ (hFOK Te hTe).2
      exact ⟨RJ, ρ', h1, h2, fun _ ↦ h3⟩
    · exact ⟨1, 1, one_pos, by norm_num, fun h ↦ absurd h hTe⟩
  choose RJf ρf hρf0 hRJρ hclampT using hclamp
  have hboxOK : ∀ Te, 0 ≤ Te → (box Te).Valid := fun Te hTe ↦
    stepFacts_suppliers_frame_ring_s_nr_2_aux_boxOK' hk hSR hκ pn hψn KD hKD hDlo hϖlo Dhi Te hTe
  have hlip : ∀ Te : ℝ, ∃ Lφ rlip ρJ : ℝ, 0 ≤ Lφ ∧ 0 < rlip ∧ 0 < ρJ ∧ (0 ≤ Te →
      (∀ pd : Evolution.Tower.PhaseData, pd.InBox (box Te) → 1 ≤ Evolution.Tower.svOf pd →
        ∀ w ∈ Icc 0 (box Te).Tera ×ˢ Evolution.Region (F Te) R γ cst r₀ ×ˢ (univ : Set
          (Fin ((F Te).k + 1) → (R2 →L[ℝ] R2))) ×ˢ
          (univ : Set (Fin ((F Te).k + 1) → (R2 →L[ℝ] R2))),
        ∀ w' ∈ Icc 0 (box Te).Tera ×ˢ Evolution.Region (F Te) R γ cst r₀ ×ˢ (univ : Set
          (Fin ((F Te).k + 1) → (R2 →L[ℝ] R2))) ×ˢ
          (univ : Set (Fin ((F Te).k + 1) → (R2 →L[ℝ] R2))),
          |Evolution.lawU (F Te) pd (RJf Te) w.1 w.2.1 w.2.2.1 w.2.2.2 -
              Evolution.lawU (F Te) pd (RJf Te) w'.1 w'.2.1 w'.2.2.1 w'.2.2.2| ≤ Lφ * ‖w - w'‖) ∧
      ∀ r : ℝ, r ≤ rlip → Lφ * (r + 3 * ρJ) ≤ 1) := by
    intro Te
    by_cases hTe : 0 ≤ Te
    · obtain ⟨Lφ, rlip, ρJ, h1, h2, h3, h4, h5⟩ := sfR_lip (F Te) (box Te) (hboxOK Te hTe) R γ
          cst r₀ hR0 hcst0
        (show 0 ≤ RJf Te by linarith only [hRJρ Te, hρf0 Te])
      exact ⟨Lφ, rlip, ρJ, h1, h2, h3, fun _ ↦ ⟨h4, h5⟩⟩
    · exact ⟨0, 1, 1, le_rfl, one_pos, one_pos, fun h ↦ absurd h hTe⟩
  choose Lf rlipf ρJf hLf0 hrlip0 hρJ0 hlipT using hlip
  obtain ⟨rden, hrden⟩ : ∃ x : ℝ, x = sfRcDen g b * sfRDenFloor T k pn KD := ⟨_, rfl⟩
  have hrden0 : 0 < rden := by
    rw [hrden]; exact stepFacts_suppliers_frame_ring_s_nr_2_aux_den_pos hk hSR hκ b pn hψn KD
  obtain ⟨rσ, hrσ⟩ : ∃ x : ℝ, x =
      min (sfRcSig g b * sfRSigFloor) ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) := ⟨_, rfl⟩
  have hrσ0 : 0 < rσ := by
    rw [hrσ]; exact lt_min (mul_pos (sfR_csig_pos g b) (by unfold sfRSigFloor; norm_num))
        (by positivity)
  have hXc0 : 0 ≤ sfRXc pn := by unfold sfRXc; have := hψn.le; positivity
  have hXp0 : 0 ≤ sfRXp T k := by unfold sfRXp; have := hψk.le; positivity
  have hlev0 : 0 < sfRLev pn := by unfold sfRLev; positivity
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hγk0 : 0 < (T.pl.P k).gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hψk
  have hNk : 0 < T.pl.N k := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; unfold LayerParams.N;
        exact Real.exp_pos _
  have hNP : 0 < (T.pl.P k).N := (T.pl.P k).N_pos
  have hθs : 0 < (T.pl.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNP _
  have hθp : 0 ≤ (T.pl.P k).thetaPark := by
    unfold LayerParams.thetaPark; exact (Real.rpow_pos_of_pos hNP _).le
  obtain ⟨Sx, hSx⟩ : ∃ x : ℝ, x = sfRXc pn + sfRXp T k + 2 := ⟨_, rfl⟩
  have hSx0 : 0 < Sx := by rw [hSx]; linarith only [hXc0, hXp0]
  obtain ⟨rGr, hrGr⟩ : ∃ x : ℝ, x = Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k /
      ((T.pl.P k).gammaStar * T.pl.N k * (T.pl.P k).thetaSeed) / 2 := ⟨_, rfl⟩
  have hrGr0 : 0 < rGr := by rw [hrGr]; positivity
  obtain ⟨rLv, hrLv⟩ : ∃ x : ℝ, x = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) /
      Real.sqrt (1 + (7 / pn.psi0) ^ 2) /
      (8 * (sfRXc pn + sfRXp T k + 2)) := ⟨_, rfl⟩
  have hrLv0 : 0 < rLv := by rw [hrLv]; positivity
  obtain ⟨rD1, hrD1⟩ : ∃ x : ℝ, x = sfRLev pn / (16 * Sx) := ⟨_, rfl⟩
  have hrD10 : 0 < rD1 := by rw [hrD1]; positivity
  obtain ⟨rD2, hrD2⟩ : ∃ x : ℝ, x = sfRLev pn ^ 2 / (16 * (sfRXc pn * sfRXp T k + 1) * Sx) :=
    ⟨_, rfl⟩
  have hrD20 : 0 < rD2 := by rw [hrD2]; positivity
  obtain ⟨Dψ, hDψ⟩ : ∃ x : ℝ, x =
      b.kapC * ((T.pl.P k).thetaSeed * T.pl.N k *
        ((sfRXp T k + 2) + 64 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed)) + 1 := ⟨_, rfl⟩
  have hDψ0 : 0 < Dψ := by rw [hDψ]; positivity
  obtain ⟨rPs, hrPs⟩ : ∃ x : ℝ, x = (b.kapC * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) / 10) / Dψ :=
    ⟨_, rfl⟩
  have hrPs0 : 0 < rPs := by rw [hrPs]; positivity
  obtain ⟨rG4, hrG4⟩ : ∃ x : ℝ, x = min rGr (min rLv (min rD1 (min rD2 rPs))) := ⟨_, rfl⟩
  have hrG40 : 0 < rG4 := by
    rw [hrG4]; exact lt_min hrGr0 (lt_min hrLv0 (lt_min hrD10 (lt_min hrD20 hrPs0)))
  obtain ⟨rO, hrO⟩ : ∃ x : ℝ, x = min 1 (min ρm (min rden (min rσ rG4))) := ⟨_, rfl⟩
  have hrO0 : 0 < rO := by
    rw [hrO]; exact lt_min one_pos (lt_min hρm0 (lt_min hrden0 (lt_min hrσ0 hrG40)))
  have hrO1 : rO ≤ 1 := by rw [hrO]; exact min_le_left _ _
  set rT : ℝ → ℝ := fun Te ↦ min rO (rlipf Te)
  have hrT0 : ∀ Te, 0 < rT Te := fun Te ↦ lt_min hrO0 (hrlip0 Te)
  have hrT1 : ∀ Te, rT Te ≤ 1 := fun Te ↦ (min_le_left _ _).trans hrO1
  refine ⟨fun Te ↦ ⟨R, γ, cst, r₀, rT Te, box Te, RJf Te, ρf Te, 3, ρJf Te⟩, ?_, ?_⟩
  · exact ⟨fun Te Te' ↦ ⟨rfl, rfl, rfl, rfl⟩, fun Te ↦
        ⟨hrT0 Te, hrT1 Te, fun hTe ↦ ⟨rfl, hboxOK Te hTe⟩⟩⟩
  intro c T' t₁ Te ρrel Λ' hρrel hDlo' hDhi' htk1 ht1T hrun hB' hreg hP htInk hrec _ hvarpi hKDc
      hKDl hU0 hjet hXjetRun hcar hnodes hrel hμ hG hκC hAf hroom
  have hA : T.AgreesUpTo T' k := hrun.1
  have hM : (T'.pl.P (k + 1)).M = pn.M := by rw [hP]; rfl
  have hst : (T'.pl.P (k + 1)).steer = pn.steer := by rw [hP]
  have hap : (T'.pl.P (k + 1)).aPrev = pn.aPrev := by rw [hP]
  have hψ0 : T'.pl.psi0 (k + 1) = pn.psi0 := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hst, hap]
  have htk_ms : T.pl.t k < T'.pl.manStart (k + 1) := by
    obtain ⟨-, -, -, -, hlt, -⟩ := hrun; exact hlt
  have hr0 : 0 < rT Te := hrT0 Te
  have ht₁Te : t₁ ≤ Te := by have : t₁ + rT Te ≤ Te := hroom; linarith only [this, hr0]
  have htkTe : T.pl.t k ≤ Te := htk1.trans ht₁Te
  have hTe0 : 0 ≤ Te := ht0.trans htkTe
  have hrρm : rT Te ≤ ρm :=
    (min_le_left _ _).trans (by rw [hrO]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hr1 : rT Te ≤ 1 := hrT1 Te
  have hRhalf : ∀ x : ℝ, x ≤
      max (max (2 * Real.exp 2 * Rk) (max KX γRt)) (max AflatMax (max Bψ 3)) → x ≤ R / 2 := by
    intro x hx; rw [hRdef]; linarith only [hx]
  have hAflR : AflatMax ≤ R := by
    have := hRhalf AflatMax ((le_max_left _ _).trans (le_max_right _ _)); linarith only [this, hR0]
  obtain ⟨hψbox1, _, hψ100⟩ :=
    stepFacts_suppliers_frame_ring_s_nr_2_aux_psi_box (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K
        hk hSR hκ pn hrun hP hpa
    Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te
  have hψbox : ((box Te).psiLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ (box Te).psiHi) ∧
      T'.pl.psi0 (k + 1) ≤ 1 / 100 := ⟨hψbox1, hψ100⟩
  have hψ100' : pn.psi0 ≤ 1 / 100 := by rw [← hψ0]; exact hψ100
  have hϖ : (T'.pl.manStart (k + 1) ≤ t₁ → (box Te).varpiLo ≤ T'.pl.varpiS k ∧
      T'.pl.varpiS k ≤ (box Te).varpiHi) ∧
      0 ≤ T'.pl.varpiS k ∧ (T'.pl.manStart (k + 1) ≤ t₁ → 0 < T'.pl.varpiS k) :=
    stepFacts_suppliers_frame_ring_s_nr_2_aux_varpi (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K hk
      hSR hκ pn hrun hP hvarpi Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te
  have hstage : ∀ u ∈ Icc (T.pl.t k) t₁, |deriv T'.pl.ψ u| ≤ 1 / 2 :=
    sfR_rec_aux_rate (hrec t₁ ⟨htk1, le_rfl⟩).1
  have hrate : (∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 1) ∧
      ContinuousOn (Evolution.rateHist T') (Icc 0 t₁) :=
    stepFacts_suppliers_frame_ring_s_nr_2_aux_rate_pair (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b)
      K hk hSR pn hrun hstage
  have hcoast : ∀ u ∈ Icc (T.pl.t k) t₁, T'.pl.manStart (k + 1) ≤ u → T'.pl.slow k u ≤ 1 →
      T'.pl.childC k u ≤ 3 / 5 :=
    sfR_rec_aux_coast (hrec t₁ ⟨htk1, le_rfl⟩).1
  have hsv : ∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₁ → 1 ≤ sv := by
    intro sv hcr hsvt
    have hms : T'.pl.manStart (k + 1) ≤ t₁ := by
      refine le_trans ?_ hsvt
      unfold Tower.TowerData.ofSlow
      have := div_nonneg hcr.1.le hϖ.2.1
      linarith only [this]
    exact sfR_book_aux_svCoast hrun.2.2.2.2.1 (sfR_book_aux_psi0_pos hSR hκ hk _ K hrun).1
      (stepFacts_suppliers_frame_ring_s_nr_2_aux_psi_box _ K hk hSR hκ pn hrun
        hP hpa 0 0 0 0 0 0 0).2.2
      (hϖ.2.2 hms) hcoast sv hcr hsvt
  have hrateR : ∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ R := fun s hs ↦ (hrate.1 s hs).trans hR1
  have hrate3 : ∀ s ∈ Icc 0 t₁, |Evolution.rateHist T' s| ≤ 3 :=
    fun s hs ↦ (hrate.1 s hs).trans (by norm_num)
  have hAflRn : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧ (T'.nbg n t₁).Aflat ≤ R :=
    fun n hn1 hn2 ↦ ⟨(hAf n hn1 hn2).1, (hAf n hn1 hn2).2.trans hAflR⟩
  obtain ⟨hcont, hHist⟩ := sfR_histOK_frame Cn b K hK χ₀ hχ η hηb T T' k pn c t₁ Te R Λ' hrun hB' hM
      hreg ht₁Te hAflRn hrate.2 hrateR
  have hψ0' : (T'.pl.P (k + 1)).psi0 = pn.psi0 := by unfold LayerParams.psi0; rw [hst, hap]
  have hMn1 : 1 ≤ (T'.pl.P (k + 1)).M := by rw [hM]; exact hpnM
  have hcov := stepFacts_suppliers_frame_ring_s_pr_1_aux_covectors K hK χ₀ hχ η b Cr Cn Cε En T T' k
      hk pn c t₁ Λ' hrun hSR hψ0' hψn
    (by rw [← hψ0]; exact hψ100.trans (by norm_num)) hMn1 (fun s hs ↦ (hrec s hs).1)
  have hcov3 : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖ :=
        fun s hs ↦ ⟨(hcov s hs).1, (hcov s hs).2.1, (hcov s hs).2.2.1⟩
  have hnClo : ∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖ :=
    fun s hs ↦ (hcov s hs).2.2.2
  have hρden' : ρrel ≤ sfRcDen g b * sfRDenFloor T k pn KD := hρrel.trans (min_le_left _ _)
  have hρσ' : ρrel ≤ sfRcSig g b * sfRSigFloor := hρrel.trans (min_le_right _ _)
  have hrden' : rT Te ≤ sfRcDen g b * sfRDenFloor T k pn KD :=
    (min_le_left _ _).trans
      (by rw [hrO, ← hrden]; exact (min_le_right _ _).trans
           ((min_le_right _ _).trans (min_le_left _ _)))
  have hrσ' : rT Te ≤ min (sfRcSig g b * sfRSigFloor) ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) :=
    (min_le_left _ _).trans
      (by rw [hrO, ← hrσ]; exact (min_le_right _ _).trans
           ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hden := stepFacts_suppliers_frame_ring_s_pr_1_aux_den b T T' k hk pn Cn hSR hκ hψn KD hKD Dlo
      Dhi Te hDlo hDhi hTe0 hϖlo t₁ ρrel (rT Te) Kφ
    hρden' hrden' hcar hrel hcov3
  have hsigW := stepFacts_suppliers_frame_ring_s_pr_1_aux_sigW b T T' k hk pn Cn hSR Te t₁ ρrel
      (rT Te) Kφ hρσ' hrσ' hcar hrel hcov3
  have hrecS : ∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) Cr
      Cε En T T' k s := fun s hs ↦ (hrec s hs).1
  have hrG4le : rT Te ≤ rG4 :=
    (min_le_left _ _).trans
        (by rw [hrO]; exact (min_le_right _ _).trans
             ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hr_Gr : rT Te ≤ rGr := hrG4le.trans (by rw [hrG4]; exact min_le_left _ _)
  have hr_Lv : rT Te ≤ rLv :=
    hrG4le.trans (by rw [hrG4]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hr_D1 : rT Te ≤ rD1 :=
    hrG4le.trans
        (by rw [hrG4]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_D2 : rT Te ≤ rD2 :=
    hrG4le.trans
        (by rw [hrG4]; exact (min_le_right _ _).trans
             ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hr_Ps : rT Te ≤ rPs :=
    hrG4le.trans
        (by rw [hrG4]; exact (min_le_right _ _).trans
             ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hrδ1 : 2 * rT Te * (sfRXc pn + sfRXp T k + 2) ≤ sfRLev pn / 8 := by
    rw [← hSx]
    have h := mul_le_mul_of_nonneg_left hr_D1 (show (0 : ℝ) ≤ 2 * Sx by positivity)
    calc 2 * rT Te * Sx = (2 * Sx) * rT Te := by ring
      _ ≤ (2 * Sx) * rD1 := h
      _ = sfRLev pn / 8 := by rw [hrD1]; field_simp; ring
  have hrδ2 : sfRXc pn * sfRXp T k * (2 * rT Te * (sfRXc pn + sfRXp T k + 2)) ≤
      sfRLev pn ^ 2 / 8 := by
    rw [← hSx]
    have hA : sfRXc pn * sfRXp T k ≤ sfRXc pn * sfRXp T k + 1 := by linarith only
    have h2 : 0 ≤ 2 * rT Te * Sx := by positivity
    have h := mul_le_mul_of_nonneg_left hr_D2 (show (0 : ℝ) ≤
        (sfRXc pn * sfRXp T k + 1) * (2 * Sx) by positivity)
    calc sfRXc pn * sfRXp T k * (2 * rT Te * Sx) ≤
          (sfRXc pn * sfRXp T k + 1) * (2 * rT Te * Sx) :=
          mul_le_mul_of_nonneg_right hA h2
      _ = ((sfRXc pn * sfRXp T k + 1) * (2 * Sx)) * rT Te := by ring
      _ ≤ ((sfRXc pn * sfRXp T k + 1) * (2 * Sx)) * rD2 := h
      _ = sfRLev pn ^ 2 / 8 := by rw [hrD2]; field_simp; ring
  have hrψ :
      b.kapC * ((T.pl.P k).thetaSeed * T.pl.N k *
        (rT Te * (sfRXp T k + 2) + 32 * (T.pl.P k).thetaPark /
          (T.pl.P k).thetaSeed * (2 * rT Te))) ≤
      b.kapC * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) / 10 := by
    have h1 : rT Te * Dψ ≤ b.kapC * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) / 10 := by
      rw [hrPs] at hr_Ps; exact (le_div_iff₀ hDψ0).1 hr_Ps
    have e :
        b.kapC * ((T.pl.P k).thetaSeed * T.pl.N k *
          (rT Te * (sfRXp T k + 2) + 32 * (T.pl.P k).thetaPark /
            (T.pl.P k).thetaSeed * (2 * rT Te))) =
        rT Te * (Dψ - 1) := by rw [hDψ]; ring
    rw [e]
    have h3 : rT Te * (Dψ - 1) ≤ rT Te * Dψ := by nlinarith only [hr0.le]
    exact h3.trans h1
  have hlevel := stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_run K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk pn c Λ' t₁ hrun hP hSR hκ
    hrecS hψ100' hcov3 Dlo Dhi KD Te (rT Te) hr0 hr1 (hr_Lv.trans (le_of_eq hrLv)) hnClo
  have hgrowth := stepFacts_suppliers_frame_ring_s_asm_4_aux_growth_of_run K hK χ₀ hχ η b Cr Cn Cε
      En T T' k hk pn c Λ' t₁ hrun hSR
    hrecS Te (rT Te) hr0 (hr_Gr.trans (le_of_eq hrGr))
  have hreads := stepFacts_suppliers_frame_ring_s_asm_4_aux_reads_of_run K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk pn c Λ' t₁ hrun hP hSR hκ
    hrecS hψ100' hcov3 Dlo Dhi KD Te (rT Te) hr0 hr1 (hr_Lv.trans (le_of_eq hrLv)) hrδ1 hrδ2 hnClo
  have hpsiSw := stepFacts_suppliers_frame_ring_s_asm_4_aux_psiAtSwitch_of_run K hK χ₀ hχ η b Cr Cn
      Cε En T T' k hk pn c Λ' t₁ hrun hSR
    hκ hrecS hcov3 Dlo Dhi KD Te (rT Te) hr0 hr1 hrψ
  have hMp1 : 1 ≤ (T.pl.P k).M := (hT1 k hk le_rfl).1
  have hUc : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
      DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0 := by
    intro hlt t ht
    obtain ⟨hU, hJ⟩ := hjet hlt t ht
    refine ⟨hU, ?_⟩
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
    exact differentiableAt_euclidean.2 fun q ↦
      ((hJ q 0 0 (by omega)).1.differentiableOn (by simp)).differentiableAt
        (Metric.isOpen_ball.mem_nhds h0)
  have hslope := stepFacts_suppliers_frame_ring_s_asm_4_aux_slope_of_run K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk pn c Λ' t₁ hrun hP hSR hκ
    hrecS htk1 hψ100' hcov3 Dlo Dhi KD Te hKD hMp1 hpnM hϖlo hvarpi hKDc hKDl hU0 hUc
  obtain ⟨_, hFrameOK⟩ := hFOK Te htkTe
  have hscal := stepFacts_suppliers_frame_ring_s_nr_2_aux_scalars
      (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K hk hSR pn hrun Tlen ht1T hstage
  have hBψR : Bψ ≤ R / 2 :=
    hRhalf Bψ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hψR : ∀ s ∈ Icc 0 t₁, |T'.pl.ψ s| ≤ R / 2 := fun s hs ↦ by
    have h := (hscal s hs).1; have hx : Xψ ≤ |Xψ| :=
      le_abs_self _; rw [← hXψ] at h; rw [hBψ] at hBψR
    have := abs_nonneg XΩ; linarith only [h, hx, hBψR, this]
  have hΩR : ∀ s ∈ Icc 0 t₁, |T'.pl.Om0 s| ≤ R / 2 := fun s hs ↦ by
    have h := (hscal s hs).2; have hx : XΩ ≤ |XΩ| :=
      le_abs_self _; rw [← hXΩ] at h; rw [hBψ] at hBψR
    have := abs_nonneg Xψ; linarith only [h, hx, hBψR, this]
  have hKφR : Kφ ≤ R / 2 := by linarith only [hKφ1, hR3]
  have hKXR : 2 * KX ≤ R := by
    have := hRhalf KX ((le_max_left _ _).trans' ((le_max_right _ _).trans' (le_max_left _ _)));
        linarith only [this]
  have hγRR : 2 * γR ≤ R := by
    have h1 : γR ≤ γRt := by
      rw [hγRt]; have he : 1 ≤ Real.exp (Kμ * Tlen) := Real.one_le_exp (by positivity)
      have h0 : 0 ≤ γR := by linarith only [hγR1]
      calc γR = 1 * γR * 1 := by ring
        _ ≤ Real.exp (Kμ * Tlen) * γR * Real.exp (Kμ * Tlen) :=
          mul_le_mul (mul_le_mul_of_nonneg_right he h0) he zero_le_one (by positivity)
    have := hRhalf γRt ((le_max_left _ _).trans' ((le_max_right _ _).trans' (le_max_right _ _)));
        linarith only [this, h1]
  have hRk : ∀ m, 1 ≤ m → m ≤ k →
      2 * (Real.exp 2 * sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β)) ≤ R := by
    intro m _ hmk
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hle : |sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β)| ≤ Rk := by
      rw [hRk]; exact Finset.single_le_sum (fun m _ ↦
          abs_nonneg (sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β))) hmem
    have h1 := le_abs_self (sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β))
    have h2 := hRhalf (2 * Real.exp 2 * Rk) ((le_max_left _ _).trans' (le_max_left _ _))
    have he : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
    have h3 : Real.exp 2 * sfRKinRr (T.pl.P m) (Cr (T.pl.P m).β) ≤ Real.exp 2 * Rk :=
      mul_le_mul_of_nonneg_left (h1.trans hle) he
    linarith only [h2, h3, hR0]
  have hrecPDE : ∀ m, 1 ≤ m → m ≤ k → T'.StagePDEAtRing Cr m t₁ := fun m hm1 hmk ↦
    (((hrec t₁ ⟨htk1, le_rfl⟩).1).2.2.1 m hm1 (by omega)).1
  have hcst8 : 2 * cst ≤ 1 / 8 := by rw [hcst]; norm_num
  have hKX0 : 0 ≤ KX := by linarith only [hKX1]
  have hndL : KX * (2 * CM pn.M * KX * (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32 := by
    rw [hKXdef]; exact hXjetSmall
  have hhalf : ∀ s ∈ Icc 0 t₁, let z₀ := Evolution.historyOf T T' b k pn Te s
      |z₀.1| ≤ R / 2 ∧ |z₀.2.1| ≤ R / 2 ∧ |z₀.2.2.1| ≤ R / 2 ∧ ‖z₀.2.2.2.1‖ ≤ g.R₀ / 4 ∧
        (∀ j : Fin (k + 2), ‖z₀.2.2.2.2.1 j‖ ≤ g.R₀ / 4) ∧
        ∀ i : Fin (k + 1),
          ‖(z₀.2.2.2.2.2 i).1‖ ≤ R / 2 ∧ IsUnit (z₀.2.2.2.2.2 i).2.1 ∧
          ‖(z₀.2.2.2.2.2 i).2.1‖ ≤ Evolution.γL (Evolution.frameOf T b k pn Te)
            (sfRr0 T k pn) i / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.1‖ ≤
            Evolution.γL (Evolution.frameOf T b k pn Te) (sfRr0 T k pn) i / 2 ∧
          IsUnit (z₀.2.2.2.2.2 i).2.2 ∧ ‖(z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          ‖Ring.inverse (z₀.2.2.2.2.2 i).2.2‖ ≤ R / 2 ∧
          (∀ x ∈ Metric.ball (0 : R2) (sfRr0 T k pn i), 2 * cst ≤
            gradSq (Analysis.Poly.eval (z₀.2.2.2.2.2 i).1) x) ∧
          2 * cst ≤ ‖Analysis.Poly.linVec (z₀.2.2.2.2.2 i).1‖ := by
    rcases eq_or_lt_of_le htk1 with heq | hlt
    · have hγ1' : 1 ≤ pn.gammaStar := by
        unfold LayerParams.gammaStar; rw [le_div_iff₀ hψn]; linarith only [hψ100']
      exact stepFacts_suppliers_frame_ring_s_pr_1_aux_half_deg b K hK χ₀ hχ η Cr Cn T T' k hk pn c
          t₁ Te Λ' R cst KX Kφ CM hCM hrun hreg hB'
        hrecPDE hT1 hRk heq.symm hM hpnM hγ1' hT1n.1 hKX2 hKX0 hKXR hndL hcst8 hψR hΩR
          hKφR hcar hnodes
    · obtain ⟨Rw, hRw, _, hlive⟩ := stepFacts_suppliers_frame_ring_s_ba_1_aux_live b K hK χ₀ hχ η Cr
          Cn Cε En k pn KJ Tlen CM Kμ
        AflatMax hκ γR hkinR hrun hreg hP htInk ht0 hlt ht1T hrec hjet hμ hG hAf hκC hT1n.1
      have hXrec : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁, ‖Rw.Xt t‖ ≤ KX := by
        intro t ht
        have hat : T'.StagePDEAtRing Cr (k + 1) t₁ :=
          (((hrec t₁ ⟨htk1, le_rfl⟩).1).2.2.2.2.2.2.1 hlt).1
        obtain ⟨R1, hR1, -, Kc, hH, -, -⟩ := hat
        have hb : ‖R1.Xt t‖ ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ^ 2 :=
          Layer.Xt_le_gauge_ring _ _ (T'.pl.P (k + 1)) R1 Kc _ hH t ht
        have hXeq : Analysis.Poly.eval (R1.Xt t) = Analysis.Poly.eval (Rw.Xt t) :=
          funext fun x ↦ (hR1.X_eq t ht x).trans (hRw.X_eq t ht x).symm
        have hj : R1.Xt t = Rw.Xt t := by
          rw [← Analysis.D3_1_jet_eval _ (R1.Xt t), ← Analysis.D3_1_jet_eval _ (Rw.Xt t), hXeq]
        have hβ : (T'.pl.P (k + 1)).β = pn.β := by rw [hP]
        rw [hj, hβ] at hb
        rw [hKXdef]; exact hb.trans (hXjetRun hlt)
      exact stepFacts_suppliers_frame_ring_s_pr_1_aux_half b K hK χ₀ hχ η Cr Cn T T' k pn c t₁ Te Λ'
          R cst KX γR Kφ CM hCM hrun hreg hB'
        hrecPDE hT1 hRk hM Rw hRw (fun t ht ↦ ⟨hXrec t ht, (hlive t ht).2⟩) hKX0 hKXR hγRR
          hndL hcst8 hψR hΩR
        hKφR hcar hnodes
  have hmem : ∀ s ∈ Icc 0 t₁, closedBall (Evolution.historyOf T T' b k pn Te s) (rT Te) ⊆
      Evolution.Region (F Te) R γ cst r₀ := fun s hs ↦
    hρm γ (fun i ↦ (hγL Te i).1) _ (hhalf s hs) (rT Te) hr0 hrρm
  have hmemR : ∀ s ∈ Icc 0 t₁, Evolution.historyOf T T' b k pn Te s ∈
      Evolution.Region (F Te) R γ cst r₀ :=
    fun s hs ↦ hmem s hs (mem_closedBall_self hr0.le)
  have htInF : ∀ n, n ≤ k + 1 → (F Te).tIn n ≤ T.pl.t k :=
    stepFacts_suppliers_frame_ring_s_nr_2_aux_tIn_le b pn Te htIn
  obtain ⟨hgradJ, hgradB⟩ :=
    hclampT Te htkTe T' t₁ ht0 htk1 ht₁Te htInF hcont hmemR hHist hrate.2 hrate3
  obtain ⟨hlipL, hlipS⟩ := hlipT Te hTe0
  have hFr : Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₁
      (⟨R, γ, cst, r₀, rT Te, box Te, RJf Te, ρf Te, 3, ρJf Te⟩ : Evolution.StepConsts k) :=
    { boxOK := hboxOK Te hTe0
      r_pos := hrT0 Te
      frameOK := hFrameOK
      tk_nonneg := ht0
      room := hroom
      cont := hcont
      mem := hmem
      histOK := hHist
      psi0 := fun _ ↦ hψbox.1
      psi_box := hψbox.1
      ρ_pos := hρf0 Te
      gradJ := hgradJ
      den := hden
      sigW_ok := hsigW
      hist_rate := fun s hs ↦ by
        have := hrate.1 s hs; change |Evolution.rateHist T' s| ≤ 3 - 2; linarith only [this]
      lipSmall := ⟨Lf Te, hLf0 Te, hlipL, hlipS (rT Te) (min_le_right _ _)⟩
      ρJ_pos := hρJ0 Te
      gradBound := hgradB
      varpi := hϖ.1
      manStart := fun _ ↦ ht0.trans htk_ms.le
      D := ⟨hDlo', hDhi'⟩
      level := hlevel
      growth := hgrowth
      steer_pos := by
        rw [hst]
        have h := hψn
        unfold LayerParams.psi0 at h
        exact pos_of_mul_pos_left h (Real.rpow_nonneg pn.aPrev_pos.le _)
      tmono := sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
      svCoast := hsv
      psiAtSwitch := hpsiSw
      reads := hreads
      slope := hslope
      manStart_le := fun m hm1 hmk ↦ by
        rw [(hA.pl.times m hmk).2]; exact (hms m hm1 hmk).trans htk1 }
  refine ⟨hFr, fun hΛ ↦ ?_⟩
  have hpn : T'.pl.P (k + 1) = pn := by
    rw [hP]; subst hΛ; rfl
  exact
    { hFr with
      pn_eq := hpn
      rampEnded := sfR_book_aux_rampEnded hSR hk
      manStart1 := sfR_book_aux_manStart1 hSR hk
      hk := hk }

end Chain
end Tower
end EulerBlowup.Ring
