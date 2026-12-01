/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StepRecordsR.PhaseBox.Basic

/-!
# Reading the run in the phase box

Along a run with stage records, every state close enough to the history has positive growth read
(`stepFacts_suppliers_frame_ring_s_asm_4_aux_growth_of_run`), a level above the level floor of the
box (`stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_run`), a crossing coefficient in range
(`stepFacts_suppliers_frame_ring_s_asm_4_aux_reads_of_run`) and an angle read in the box
(`stepFacts_suppliers_frame_ring_s_asm_4_aux_psiAtSwitch_of_run`). The slope of the over-tilt
factor at every crossing lies in the slope range
(`stepFacts_suppliers_frame_ring_s_asm_4_aux_slope_of_run`), and a run that has not landed has an a
priori length (`stepFactsR_suppliers_aux_tlen`). The constants and the box `sfRBox` are in
`EulerBlowup.StageStep.StepRecordsR.PhaseBox.Basic`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The growth read of a frame is 1-Lipschitz in the state. -/
private theorem sfR_reads_s_tr_1_aux_growth_lip (F : Evolution.Frame g) (hk : F.k ≠ 0)
    (z z' : Evolution.E F) :
    |Evolution.growthOf F z - Evolution.growthOf F z'| ≤ ‖z - z'‖ := by
  unfold Evolution.growthOf
  rw [dite_eq_right hk, dite_eq_right hk]
  set i : Fin (F.k + 1) := ⟨F.k - 1, by omega⟩
  have hs6 : ‖(z - z').2.2.2.2.2‖ ≤ ‖z - z'‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))))
  have h1 : ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ ≤ ‖z - z'‖ := by
    calc ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ = ‖((z - z').2.2.2.2.2 i).2.2‖ := by rfl
      _ ≤ ‖((z - z').2.2.2.2.2 i).2‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2.2.2.2 i‖ := norm_snd_le _
      _ ≤ ‖(z - z').2.2.2.2.2‖ := norm_le_pi_norm _ i
      _ ≤ ‖z - z'‖ := hs6
  have h2 : |((z.2.2.2.2.2 i).2.2 (e 0)) 0 - ((z'.2.2.2.2.2 i).2.2 (e 0)) 0| ≤
      ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ := by
    have he : ‖(e 0 : R2)‖ = 1 := by simp [e]
    calc |((z.2.2.2.2.2 i).2.2 (e 0)) 0 - ((z'.2.2.2.2.2 i).2.2 (e 0)) 0| =
          |(((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)) 0| := by
          rfl
      _ ≤ ‖((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)‖ := by
          have := PiLp.norm_apply_le (((z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2) (e 0)) 0
          rwa [Real.norm_eq_abs] at this
      _ ≤ ‖(z.2.2.2.2.2 i).2.2 - (z'.2.2.2.2.2 i).2.2‖ * ‖(e 0 : R2)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [he, mul_one]
  exact h2.trans h1

/-- The last layer parameters of the frame of the stage are those of layer `k`. -/
private theorem sfR_reads_s_tr_1_aux_Pk (T : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ)
    (pn : LayerParams) (Te : ℝ) :
    (Evolution.frameOf T b k pn Te).P (Evolution.frameOf T b k pn Te).k = T.pl.P k := by
  change (if k ≤ k then T.pl.P k else pn) = T.pl.P k
  rw [ite_eq_left le_rfl]

/-- If the growth of layer `k` stays at least `G` on the stage, every state within `r ≤ G/2` of the
history has positive growth read. -/
private theorem sfR_reads_s_tr_1_aux_growth_of_data (T T' : TowerData g κc Pr)
    (b : RingBaseParams g)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams)
    (t₁ : ℝ) (htIn : T'.pl.tIn k = T.pl.tIn k) (htIn_le : T.pl.tIn k ≤ T.pl.t k)
    {G : ℝ} (hg : ∀ s ∈ Icc (T.pl.t k) t₁, G ≤ T'.pl.growth k s) :
    ∀ r, 0 < r → r ≤ G / 2 → ∀ Te, ∀ s ∈ Icc (T.pl.t k) t₁,
      ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r, 0 <
        Evolution.growthOf (Evolution.frameOf T b k pn Te) z := by
  intro r hr hrg Te s hs z hz
  have hk0 : k ≠ 0 := by omega
  have hkF : (Evolution.frameOf T b k pn Te).k ≠ 0 := hk0
  have hlip := sfR_reads_s_tr_1_aux_growth_lip (Evolution.frameOf T b k pn Te) hkF z
      (Evolution.historyOf T T' b k pn Te s)
  have htIn_s : T.pl.tIn k ≤ s := htIn_le.trans hs.1
  have hread : Evolution.growthOf (Evolution.frameOf T b k pn Te)
      (Evolution.historyOf T T' b k pn Te s) =
      T'.pl.growth k s := by
    unfold Evolution.growthOf
    rw [dite_eq_right hkF]
    change (T'.pl.Rhat (k - 1 + 1) (max s (T.pl.tIn (k - 1 + 1))) (T.pl.tIn (k - 1 + 1)) (e 0)) 0 =
        T'.pl.Rhat k s (T'.pl.tIn k) (e 0) 0
    rw [Nat.sub_add_cancel hk, max_eq_left htIn_s, htIn]
  rw [hread] at hlip
  have hzr : ‖z - Evolution.historyOf T T' b k pn Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  have := hg s hs
  linarith [(abs_le.1 (hlip.trans hzr)).1]

/-- If the child slope lies in `[3/4, 7]` on `S`, every state close enough to the history has
crossing coefficient `Cof ∈ [1/2, 8]`. -/
private theorem sfR_reads_s_tr_1_aux_reads_of_data (T T' : TowerData g κc Pr)
    (b : RingBaseParams g) (k : ℕ)
    (pn : LayerParams)
    (htIn_le : T.pl.tIn k ≤ T.pl.t k) (S : Set ℝ) (hS : S ⊆ Ici (T.pl.t k))
    {ℓ r BC BP : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hBC : 0 ≤ BC)
    (hBP : 0 ≤ BP) (hψ : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1)
    (hnC : ∀ s ∈ S, ‖T'.pl.xiN (k + 1) s‖ ≤ BC) (hnP : ∀ s ∈ S, ‖T'.pl.xiN k s‖ ≤ BP)
    (hC : ∀ s ∈ S, 3 / 4 ≤ T'.pl.childC k s ∧ T'.pl.childC k s ≤ 7) (Te : ℝ)
    (hlev : ∀ s ∈ S, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r, ℓ ≤
      Evolution.level (Evolution.frameOf T b k pn Te) z)
    (hδ1 : 2 * r * (BC + BP + 2) ≤ ℓ / 8) (hδ2 : BC * BP * (2 * r * (BC + BP + 2)) ≤ ℓ ^ 2 / 8) :
    ∀ s ∈ S, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
      1 / 2 ≤ Evolution.Cof (Evolution.frameOf T b k pn Te) (T'.pl.psi0 (k + 1)) z ∧
      Evolution.Cof (Evolution.frameOf T b k pn Te) (T'.pl.psi0 (k + 1)) z ≤ 8 := by
  intro s hs z hz
  have hsk : T.pl.t k ≤ s := hS hs
  have htIn1 : T.pl.tIn (k + 1) ≤ s := by simpa [Tower.TowerData.tIn] using hsk
  have htIn0 : T.pl.tIn k ≤ s := htIn_le.trans hsk
  obtain ⟨hcX, hpX, -, hCof⟩ := Evolution.historyOf_reads T T' b k pn Te s htIn1 htIn0
  refine sfR_reads_s_tr_1_aux_reads_core _ _ z hℓ hr hr1 hBC hBP hψ (by rw [hcX]; exact hnC s hs)
    (by rw [hpX]; exact hnP s hs) (hlev s hs z hz) (hlev s hs _ (mem_closedBall_self hr.le))
    (by rwa [mem_closedBall, dist_eq_norm] at hz) (by rw [hCof]; exact hC s hs) hδ1 hδ2

/-- Near the history the angle read `θ (κ_c A_grad)^(-1/3)` stays between `θ (2 a_hi)^(-1/3)` and
`θ (0.9 a_lo)^(-1/3)`, when the run keeps `κ_c A_grad` in `[a_lo, a_hi]` and `r` is small. -/
private theorem sfR_reads_s_tr_1_aux_psiAtSwitch_of_data (T T' : TowerData g κc Pr)
    (b : RingBaseParams g)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams)
    (t₁ : ℝ) (hP : T'.pl.P k = T.pl.P k) (hN : T'.pl.N k = T.pl.N k)
    (htIn : T'.pl.tIn k = T.pl.tIn k) (htIn_le : T.pl.tIn k ≤ T.pl.t k)
    (hκ : 0 < κc) {θ aLo aHi Gmax BP : ℝ} (hθ : 0 ≤ θ)
    (haLo : 0 < aLo) (haLH : aLo ≤ aHi) (hG : 0 ≤ Gmax)
    (hpath : ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.ramp k s = 1 ∧ 0 ≤ T'.pl.growth k s ∧
      T'.pl.growth k s ≤ Gmax ∧ ‖T'.pl.xiN k s‖ ≤ BP ∧
      aLo ≤ κc * T'.pl.Agrad k s ∧ κc * T'.pl.Agrad k s ≤ aHi) :
    ∀ r, 0 < r → r ≤ 1 → κc * ((T.pl.P k).thetaSeed * T.pl.N k * (r * (BP + 2) + Gmax * (2 * r))) ≤
      aLo / 10 →
      ∀ Te, ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
        θ * (2 * aHi) ^ (-(1 / 3 : ℝ)) ≤
          θ * (κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z) ^
          (-(1 / 3 : ℝ)) ∧
        θ * (κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z) ^ (-(1 / 3 : ℝ)) ≤
          θ * (0.9 * aLo) ^ (-(1 / 3 : ℝ)) := by
  intro r hr hr1 hsmall Te s hs z hz
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hramp, hg0, hgG, hxB, haL, haH⟩ := hpath s hs
  have htIn0 : T.pl.tIn k ≤ s := htIn_le.trans hs.1
  have htIn1 : T.pl.tIn (k + 1) ≤ s := by simpa [Tower.TowerData.tIn] using hs.1
  obtain ⟨-, hpX, -, -⟩ := Evolution.historyOf_reads T T' b k pn Te s htIn1 htIn0
  have hPk := sfR_reads_s_tr_1_aux_Pk T b k pn Te
  have hkF : (Evolution.frameOf T b k pn Te).k ≠ 0 := hk0
  have hgrowth_h : Evolution.growthOf (Evolution.frameOf T b k pn Te)
      (Evolution.historyOf T T' b k pn Te s) =
      T'.pl.growth k s := by
    unfold Evolution.growthOf
    rw [dite_eq_right hkF]
    change (T'.pl.Rhat (k - 1 + 1) (max s (T.pl.tIn (k - 1 + 1))) (T.pl.tIn (k - 1 + 1)) (e 0)) 0 =
        T'.pl.Rhat k s (T'.pl.tIn k) (e 0) 0
    rw [Nat.sub_add_cancel hk, max_eq_left htIn0, htIn]
  have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
  have hNpos : 0 < T.pl.N k := by
    unfold Tower.TowerData.N; split
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hAof : ∀ w : Evolution.E (Evolution.frameOf T b k pn Te),
      Evolution.AgradOf (Evolution.frameOf T b k pn Te) w =
      (T.pl.P k).thetaSeed * |Evolution.growthOf (Evolution.frameOf T b k pn Te) w| *
        (T.pl.N k * ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) w‖) := by
    intro w
    have hNk : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, hk0]
    unfold Evolution.AgradOf
    rw [ite_eq_right hkF]
    have hNn : 0 ≤ (T.pl.P k).N := (Real.exp_pos _).le
    rw [hPk, hNk, norm_smul, Real.norm_of_nonneg hNn, Tower.TowerData.sgnAmp, abs_mul, abs_mul,
        abs_neg, abs_one,
      one_mul, abs_of_pos hseed]
  have hApath : T'.pl.Agrad k s = (T.pl.P k).thetaSeed * T'.pl.growth k s *
      (T.pl.N k * ‖T'.pl.xiN k s‖) := by
    change |T'.pl.Theta k s| * ‖T'.pl.N k • T'.pl.xiN k s‖ = _
    have hΘ : T'.pl.Theta k s =
        Tower.TowerData.sgnAmp * (T'.pl.ramp k s * (T'.pl.P k).thetaSeed * T'.pl.growth k s) := by
      simp [Tower.TowerData.Theta, hk0]
    rw [hΘ, hramp, hP, hN, norm_smul, Real.norm_of_nonneg hNpos.le, Tower.TowerData.sgnAmp, one_mul,
        abs_mul, abs_neg,
      abs_one, one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
  have hAh : Evolution.AgradOf (Evolution.frameOf T b k pn Te)
      (Evolution.historyOf T T' b k pn Te s) =
      T'.pl.Agrad k s := by
    cas
  have hglip := sfR_reads_s_tr_1_aux_growth_lip (Evolution.frameOf T b k pn Te) hkF z
      (Evolution.historyOf T T' b k pn Te s)
  obtain ⟨-, hplip⟩ := sfR_reads_s_tr_1_aux_reads_lip (Evolution.frameOf T b k pn Te) z
      (Evolution.historyOf T T' b k pn Te s)
  have hzr : ‖z - Evolution.historyOf T T' b k pn Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  rw [hgrowth_h] at hglip
  rw [hpX] at hplip
  have hpz : ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) z‖ ≤ BP + 2 * r := by
    have := norm_sub_norm_le (Evolution.parentXi (Evolution.frameOf T b k pn Te) z)
        (T'.pl.xiN k s); linarith
  have hdg : |(|Evolution.growthOf (Evolution.frameOf T b k pn Te) z| - T'.pl.growth k s)| ≤ r := by
    have := abs_abs_sub_abs_le_abs_sub (Evolution.growthOf (Evolution.frameOf T b k pn Te) z)
        (T'.pl.growth k s)
    rw [abs_of_nonneg hg0] at this
    exact this.trans (hglip.trans hzr)
  have hdp : |‖Evolution.parentXi (Evolution.frameOf T b k pn Te) z‖ - ‖T'.pl.xiN k s‖| ≤ 2 * r :=
    (abs_norm_sub_norm_le _ _).trans (hplip.trans (by linarith))
  have hdiff : |Evolution.AgradOf (Evolution.frameOf T b k pn Te) z - T'.pl.Agrad k s| ≤
      (T.pl.P k).thetaSeed * T.pl.N k * (r * (BP + 2) + Gmax * (2 * r)) := by
    rw [hAof, hApath]
    have hrepr : (T.pl.P k).thetaSeed * |Evolution.growthOf (Evolution.frameOf T b k pn Te) z| *
        (T.pl.N k * ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) z‖) -
        (T.pl.P k).thetaSeed * T'.pl.growth k s * (T.pl.N k * ‖T'.pl.xiN k s‖) =
        (T.pl.P k).thetaSeed * T.pl.N k *
          ((|Evolution.growthOf (Evolution.frameOf T b k pn Te) z| - T'.pl.growth k s) *
          ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) z‖ +
          T'.pl.growth k s * (‖Evolution.parentXi (Evolution.frameOf T b k pn Te)
            z‖ - ‖T'.pl.xiN k s‖)) := by ring
    rw [hrepr, abs_mul, abs_of_pos (mul_pos hseed hNpos)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hseed hNpos).le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      calc |(|Evolution.growthOf (Evolution.frameOf T b k pn Te) z| - T'.pl.growth k s)| *
            ‖Evolution.parentXi (Evolution.frameOf T b k pn Te) z‖
          ≤ r * (BP + 2 * r) := mul_le_mul hdg hpz (norm_nonneg _) hr.le
        _ ≤ r * (BP + 2) := by nlinarith
    · rw [abs_mul, abs_of_nonneg hg0]
      exact mul_le_mul hgG hdp (abs_nonneg _) hG
  have hε : κc * |Evolution.AgradOf (Evolution.frameOf T b k pn Te) z -
      T'.pl.Agrad k s| ≤ aLo / 10 :=
    (mul_le_mul_of_nonneg_left hdiff hκ.le).trans hsmall
  have hlo : 0.9 * aLo ≤ κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z := by
    have : κc * (T'.pl.Agrad k s - Evolution.AgradOf (Evolution.frameOf T b k pn Te) z) ≤
        aLo / 10 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ.le) hε
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  have hhi : κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z ≤ 2 * aHi := by
    have : κc * (Evolution.AgradOf (Evolution.frameOf T b k pn Te) z - T'.pl.Agrad k s) ≤
        aLo / 10 :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le) hε
    nlinarith
  have hpos : 0 < κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z := by linarith
  have hanti : ∀ {a b' : ℝ}, 0 < a → a ≤ b' → b' ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) :=
    fun ha hab ↦
    Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_left (hanti hpos hhi) hθ,
      mul_le_mul_of_nonneg_left (hanti (by linarith) hlo) hθ⟩

/-- Towers that agree through stage `k` share the stage times, parameters, frequency, insertion time
and flat amplitude of layer `k`, and `N_{k-1}`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_agree {T T' : TowerData g κc Pr}
    {Cn : ℝ → ℝ}
    {k : ℕ} (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed Cn k) :
    T'.pl.t k = T.pl.t k ∧ T'.pl.P k = T.pl.P k ∧ T'.pl.N k = T.pl.N k ∧ T'.pl.tIn k = T.pl.tIn k ∧
      T'.pl.Aflat k = T.pl.Aflat k ∧ (∀ m, m ≤ k → T'.pl.t m = T.pl.t m) ∧
      T'.pl.N (k - 1) = T.pl.N (k - 1) ∧
      T.pl.tIn k ≤ T.pl.t k := by
  have hk0 : k ≠ 0 := by omega
  have hAp := hA.pl
  have ht : ∀ m, m ≤ k → T'.pl.t m = T.pl.t m := fun m hm ↦ (hAp.times m hm).1
  have hP : T'.pl.P k = T.pl.P k := (hAp.params k le_rfl).1
  have hN : T'.pl.N k = T.pl.N k := by simp [Tower.TowerData.N, hk0, hP]
  have htIn : T'.pl.tIn k = T.pl.tIn k := ht (k - 1) (Nat.sub_le k 1)
  have htIn_le : T.pl.tIn k ≤ T.pl.t k :=
    (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)
  have hNp : T'.pl.N (k - 1) = T.pl.N (k - 1) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · simp [Tower.TowerData.N, h0, hAp.base]
    · simp [Tower.TowerData.N, hpos.ne', (hAp.params (k - 1) (Nat.sub_le k 1)).1]
  have hX : T'.pl.X k (T.pl.t k) = T.pl.X k (T.pl.t k) :=
    (hAp.fields k le_rfl (T.pl.t k) le_rfl).2.2.2
  have hxiN : T'.pl.xiN k (T.pl.t k) = T.pl.xiN k (T.pl.t k) := by
    simp [Tower.TowerData.xiN, hk0, hX]
  have hRhat : T'.pl.Rhat k (T.pl.t k) (T.pl.tIn k) = T.pl.Rhat k (T.pl.t k) (T.pl.tIn k) :=
    (hAp.kin k le_rfl (T.pl.tIn k) htIn_le (T.pl.t k) le_rfl).2
  have hgrowth : T'.pl.growth k (T.pl.t k) = T.pl.growth k (T.pl.t k) := by
    change T'.pl.Rhat k (T.pl.t k) (T'.pl.tIn k) (e 0) 0 =
        T.pl.Rhat k (T.pl.t k) (T.pl.tIn k) (e 0) 0
    rw [htIn, hRhat]
  have hramp : T'.pl.ramp k (T.pl.t k) = T.pl.ramp k (T.pl.t k) := by
    change Pr.wb (T'.pl.N (k - 1) * (T.pl.t k - T'.pl.tIn k)) =
        Pr.wb (T.pl.N (k - 1) * (T.pl.t k - T.pl.tIn k))
    rw [hNp, htIn]
  have hΘ : T'.pl.Theta k (T.pl.t k) = T.pl.Theta k (T.pl.t k) := by
    simp [Tower.TowerData.Theta, hk0, hP, hgrowth, hramp]
  have hAflat : T'.pl.Aflat k = T.pl.Aflat k := by
    change T'.pl.Agrad k (T'.pl.t k) = T.pl.Agrad k (T.pl.t k)
    rw [ht k le_rfl]
    change |T'.pl.Theta k (T.pl.t k)| * ‖T'.pl.N k • T'.pl.xiN k (T.pl.t k)‖ =
        |T.pl.Theta k (T.pl.t k)| * ‖T.pl.N k • T.pl.xiN k (T.pl.t k)‖
    rw [hΘ, hN, hxiN]
  exact ⟨ht k le_rfl, hP, hN, htIn, hAflat, ht, hNp, htIn_le⟩

/-- Along the stage the parent layer `k` has finished its ramp, its growth is at most
`32 θ_park/θ_seed`, its wave vector lies between `e^(-10⁻⁶) A_flat/(32 θ_park N_k)` and `γ*`, and
`κ_c A_grad` lies in the amplitude window. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_lever_path (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) :
    ∀ s ∈ Icc (T.pl.t k) t₁,
      T'.pl.ramp k s = 1 ∧ 0 ≤ T'.pl.growth k s ∧
      T'.pl.growth k s ≤ 32 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed ∧
      ‖T'.pl.xiN k s‖ ≤ (T.pl.P k).gammaStar ∧
      Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k / (32 * (T.pl.P k).thetaPark * T.pl.N k) ≤
        ‖T'.pl.xiN k s‖ ∧
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ κc * T'.pl.Agrad k s ∧ κc * T'.pl.Agrad k s ≤
        κc * (Real.exp 0.123 * T.pl.Aflat k) := by
  intro s hs
  have hk0 : k ≠ 0 := by omega
  have hA := hrun.1
  obtain ⟨_, hP', hN', htIn', hAflat', _, hNp, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  obtain ⟨hcond, -, hpde, -⟩ := hrec s hs
  have htIn : T'.pl.tIn k ≤ s := by rw [htIn']; exact htIn_le.trans hs.1
  have hflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
  have hpark : 0 < (T.pl.P k).thetaPark := (T.pl.P k).thetaPark_pos
  have hNpos : 0 < T.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hNprev : 0 < T.pl.N (k - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1)
  have hramp : T'.pl.ramp k s = 1 := by
    change Pr.wb (T'.pl.N (k - 1) * (s - T'.pl.tIn k)) = 1
    apply Pr.hw.one
    rw [hNp, htIn']
    have hre := hSR.ramp_end k hk le_rfl
    have h1 : (T.pl.N (k - 1))⁻¹ ≤ s - T.pl.tIn k := by linarith [hs.1]
    calc (1 : ℝ) = T.pl.N (k - 1) * (T.pl.N (k - 1))⁻¹ := by field_simp
      _ ≤ T.pl.N (k - 1) * (s - T.pl.tIn k) := mul_le_mul_of_nonneg_left h1 hNprev.le
  have hst : T'.StagePDEAtRing Cr k s := (hpde k hk le_rfl).1
  obtain ⟨R, hK', hAmp, -⟩ := hst
  have hgrowth : R.growth s = T'.pl.growth k s := by
    rw [← (Layer.Rtil_design R s).1]
    change R.Rtil s (T'.pl.tIn k) (e 0) 0 = T'.pl.Rhat k s (T'.pl.tIn k) (e 0) 0
    rw [hK'.Rtil_eq (T'.pl.tIn k) ⟨le_rfl, htIn⟩ s ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ := hAmp s (show s ∈ Icc (T'.nbg k s).tIn (T'.nbg k s).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth, hP'] at hg2
  rw [hgrowth] at hg0
  have hgG : T'.pl.growth k s ≤ 32 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed := by
    rw [le_div_iff₀ hseed]; linarith
  have hstretch := (hcond.2.2.1 k hk le_rfl).1.stretch s ⟨htIn, le_rfl⟩
  have hxiN : ‖T'.pl.xiN k s‖ ≤ (T.pl.P k).gammaStar := by
    have h : ‖T'.pl.xi k s‖ = T.pl.N k * ‖T'.pl.xiN k s‖ := by
      change ‖T'.pl.N k • T'.pl.xiN k s‖ = _; rw [norm_smul, hN', Real.norm_of_nonneg hNpos.le]
    rw [h, hP', hN'] at hstretch
    nlinarith
  have hAw := hcond.2.2.2.2.1 s ⟨hs.1, le_rfl⟩
  rw [hAflat'] at hAw
  obtain ⟨hlo, hhi⟩ := hAw
  rw [le_div_iff₀ hflat] at hlo
  rw [div_le_iff₀ hflat] at hhi
  have hApath : T'.pl.Agrad k s = (T.pl.P k).thetaSeed * T'.pl.growth k s *
      (T.pl.N k * ‖T'.pl.xiN k s‖) := by
    change |T'.pl.Theta k s| * ‖T'.pl.N k • T'.pl.xiN k s‖ = _
    have hΘ : T'.pl.Theta k s =
        Tower.TowerData.sgnAmp * (T'.pl.ramp k s * (T'.pl.P k).thetaSeed * T'.pl.growth k s) := by
      simp [Tower.TowerData.Theta, hk0]
    rw [hΘ, hramp, hP', norm_smul, hN', Real.norm_of_nonneg hNpos.le,
        Tower.TowerData.sgnAmp, one_mul,
        abs_mul, abs_neg,
      abs_one, one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
  have hfloor : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k / (32 * (T.pl.P k).thetaPark * T.pl.N k) ≤
      ‖T'.pl.xiN k s‖ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (T.pl.P k).thetaSeed * T'.pl.growth k s ≤ 32 * (T.pl.P k).thetaPark := by nlinarith
    calc Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T'.pl.Agrad k s := hlo
      _ = ((T.pl.P k).thetaSeed * T'.pl.growth k s) * (T.pl.N k * ‖T'.pl.xiN k s‖) := by rw [hApath]
      _ ≤ (32 * (T.pl.P k).thetaPark) * (T.pl.N k * ‖T'.pl.xiN k s‖) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hNpos.le (norm_nonneg _))
      _ = ‖T'.pl.xiN k s‖ * (32 * (T.pl.P k).thetaPark * T.pl.N k) := by ring
  exact ⟨hramp, hg0, hgG, hxiN, hfloor, mul_le_mul_of_nonneg_left hlo hκ.le,
      mul_le_mul_of_nonneg_left hhi hκ.le⟩

/-- Along the stage `⟪ξ_{k+1}^⊥, ξ_k⟫ > 0` and `|⟪ξ_{k+1}, ξ_k⟫|` is at most `max(1, 7/p_lo)` times
it, and after a crossing the child slope stays in `[3/4, 7]`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_childC (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hSR : T.StateRed Cn k)
    (hκ : 0 < κc) (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    {pLo pHi : ℝ} (hpLo : 0 < pLo) (hpHi : pHi ≤ 1 / 100) (hψpos : 0 < T'.pl.psi0 (k + 1))
    (hpbox : T'.pl.manStart (k + 1) ≤ t₁ → pLo ≤ T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ pHi) :
    (∀ s ∈ Icc (T.pl.t k) t₁, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ∧
      |inner ℝ (T'.pl.xiN (k + 1) s) (T'.pl.xiN k s)| ≤
          max 1 (7 / pLo) * inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s)) ∧
    (∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₁ →
      ∀ s ∈ Icc (T'.pl.ofSlow k sv) t₁, 3 / 4 ≤ T'.pl.childC k s ∧ T'.pl.childC k s ≤ 7) := by
  obtain ⟨hA, -, -, -, htkm, -, -, -, -, hwin, -, -, -, -, -, -, -, -, -, -⟩ := id hrun
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hratio : ∀ s, inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) ≠ 0 →
      inner ℝ (T'.pl.xiN (k + 1) s) (T'.pl.xiN k s) =
        T'.pl.childC k s / T'.pl.psi0 (k + 1) * inner ℝ (perp (T'.pl.xiN (k + 1) s))
          (T'.pl.xiN k s) := by
    intro s hne
    have hw : T'.pl.xiN k s ≠ 0 := by intro h0; apply hne; rw [h0, inner_zero_right]
    unfold Tower.TowerData.childC
    rw [inner_smul_right, inner_smul_right]
    field_simp
  have hCbd : ∀ s ∈ Icc (T.pl.t k) t₁, |T'.pl.childC k s| ≤
      max 1 (7 / pLo) * T'.pl.psi0 (k + 1) := by
    intro s hs
    obtain ⟨-, hdrive, -⟩ := hrec s hs
    obtain ⟨-, -, -, -, hcap, -, hlow, -⟩ := hdrive
    rcases lt_or_ge s (T'.pl.manStart (k + 1)) with hlt | hge
    · have hlo : -(T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k s := by grind
      have hhi : T'.pl.childC k s < T'.pl.psi0 (k + 1) := by grind
      rw [abs_le]
      constructor <;> nlinarith [le_max_left 1 (7 / pLo), hψpos]
    · have hhi := hcap hge
      have hlo : -1 ≤ T'.pl.childC k s := (hlow s ⟨hs.1, le_rfl⟩).2 hge
      obtain ⟨hpl, -⟩ := hpbox (hge.trans hs.2)
      have h7 : (7 : ℝ) ≤ 7 / pLo * T'.pl.psi0 (k + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpLo]; nlinarith
      rw [abs_le]
      constructor <;> nlinarith [le_max_right 1 (7 / pLo), hψpos]
  refine ⟨fun s hs ↦ ?_, fun sv hsv _ s hs ↦ ?_⟩
  · obtain ⟨-, hdrive, -⟩ := hrec s hs
    have hlev : 0 < inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s) := hdrive.2.2.2.1
    refine ⟨hlev, ?_⟩
    rw [hratio s hlev.ne', abs_mul, abs_of_pos hlev]
    refine mul_le_mul_of_nonneg_right ?_ hlev.le
    rw [abs_div, abs_of_pos hψpos, div_le_iff₀ hψpos]
    exact hCbd s hs
  · have hϖ0 : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; exact mul_nonneg hψpos.le (Real.sqrt_nonneg _)
    have hofs : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv := by
      unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
    have hman : T'.pl.manStart (k + 1) ≤ s := hofs.trans hs.1
    have hst : s ∈ Icc (T.pl.t k) t₁ := ⟨(htkm.le.trans hman), hs.2⟩
    obtain ⟨_, hdrive, -⟩ := hrec s hst
    obtain ⟨-, -, hfloor, -, hcap, -⟩ := hdrive
    have hmst : T'.pl.manStart (k + 1) ∈ Icc (T.pl.t k) t₁ := ⟨htkm.le, hman.trans hs.2⟩
    obtain ⟨hcondm, -⟩ := hrec _ hmst
    have hAw := (hcondm.2.2.2.2.1 (T'.pl.manStart (k + 1)) ⟨htkm.le, le_rfl⟩).1
    have hAflat' : T'.pl.Aflat k = T.pl.Aflat k :=
      (stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR).2.2.2.2.1
    have hApos : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
      rw [hAflat', le_div_iff₀ (hSR.Aflat_pos k le_rfl)] at hAw
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hSR.Aflat_pos k le_rfl)) hAw
    have hϖ : 0 < T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; exact mul_pos hψpos (Real.sqrt_pos.2 (mul_pos hκ hApos))
    have hslow : sv ≤ T'.pl.slow k s := by
      have h1 : T'.pl.slow k s = T'.pl.varpiS k * (s - T'.pl.manStart (k + 1)) := rfl
      have h2 : T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k ≤ s := hs.1
      rw [h1]
      have h3 : sv / T'.pl.varpiS k ≤ s - T'.pl.manStart (k + 1) := by linarith
      rwa [div_le_iff₀' hϖ] at h3
    have hfl := hfloor hman ⟨sv, ⟨hsv.1.le, hslow⟩, hsv.2.2⟩
    obtain ⟨_, hph⟩ := hpbox (hman.trans hs.2)
    exact ⟨(Tower.stepFacts_suppliers_aux_tan _ hψpos (hph.trans hpHi)).trans hfl, hcap hman⟩

/-- Along the stage the growth of layer `k` stays at least `e^(-10⁻⁶) A_flat / (γ* N_k θ_seed)`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_growth_path (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme) (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hSR : T.StateRed Cn k)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) :
    ∀ s ∈ Icc (T.pl.t k) t₁,
      Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k /
        ((T.pl.P k).gammaStar * T.pl.N k * (T.pl.P k).thetaSeed) ≤ T'.pl.growth k s := by
  intro s hs
  have hk0 : k ≠ 0 := by omega
  have hA := hrun.1
  obtain ⟨ht', hP', hN', htIn', hAflat', _, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  obtain ⟨hcond, -, hpde, -⟩ := hrec s hs
  have hAw := (hcond.2.2.2.2.1 s ⟨hs.1, le_rfl⟩).1
  have htIn : T'.pl.tIn k ≤ s := by rw [htIn']; exact htIn_le.trans hs.1
  have htk : T'.pl.t k ≤ s := by rw [ht']; exact hs.1
  have hstretch := (hcond.2.2.1 k hk le_rfl).1.stretch s ⟨htIn, le_rfl⟩
  have hst : T'.StagePDEAtRing Cr k s := (hpde k hk le_rfl).1
  obtain ⟨R, hK', hAmp, -⟩ := hst
  have hgrowth : R.growth s = T'.pl.growth k s := by
    rw [← (Layer.Rtil_design R s).1]
    change R.Rtil s (T'.pl.tIn k) (e 0) 0 = T'.pl.Rhat k s (T'.pl.tIn k) (e 0) 0
    rw [hK'.Rtil_eq (T'.pl.tIn k) ⟨le_rfl, htIn⟩ s ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, -⟩ := hAmp s (show s ∈ Icc (T'.nbg k s).tIn (T'.nbg k s).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth] at hg0
  have hflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hψ : 0 < T.pl.psi0 k := by
    have h := (hSR.W3_stretch k hk le_rfl).1
    rcases lt_or_ge 0 (T.pl.psi0 k) with h' | h'
    · exact h'
    · nlinarith [norm_nonneg (T.pl.xiN k (T.pl.t k))]
  have hγ : 0 < (T.pl.P k).gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hψ
  have hNpos : 0 < T.pl.N k := by
    exact TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
  have hw : 0 ≤ T'.pl.ramp k s ∧ T'.pl.ramp k s ≤ 1 := Layer.wb_mem_Icc Pr _
  have hAgrad : T'.pl.Agrad k s ≤ ((T.pl.P k).thetaSeed * T'.pl.growth k s) *
      ((T.pl.P k).gammaStar * T.pl.N k) := by
    have hΘ : |T'.pl.Theta k s| ≤ (T.pl.P k).thetaSeed * T'.pl.growth k s := by
      have hfun : T'.pl.Theta k s =
          Tower.TowerData.sgnAmp * (T'.pl.ramp k s * (T'.pl.P k).thetaSeed * T'.pl.growth k s) := by
        simp [Tower.TowerData.Theta, hk0]
      rw [hfun, hP', Tower.TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg hw.1 hseed.le) hg0)]
      calc T'.pl.ramp k s * (T.pl.P k).thetaSeed * T'.pl.growth k s ≤
            1 * (T.pl.P k).thetaSeed * T'.pl.growth k s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hseed.le) hg0
        _ = (T.pl.P k).thetaSeed * T'.pl.growth k s := by ring
    have hξ : ‖T'.pl.xi k s‖ ≤ (T.pl.P k).gammaStar * T.pl.N k := by
      rw [← hP', ← hN']; exact hstretch
    change |T'.pl.Theta k s| * ‖T'.pl.xi k s‖ ≤ _
    exact mul_le_mul hΘ hξ (norm_nonneg _) (mul_nonneg hseed.le hg0)
  have hlow : Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T'.pl.Agrad k s := by
    rw [hAflat'] at hAw
    rwa [le_div_iff₀ hflat] at hAw
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlow, hAgrad]

/-- With the parent wave vector in `[c_P, B_P]`, every state close enough to the history has level
strictly above `ℓ` for `ℓ ≤ c_C c_P / (2 √(1 + K²))`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_data_strict
    (T T' : TowerData g κc Pr)
    (b : RingBaseParams g) (k : ℕ) (pn : LayerParams)
    (t₁ : ℝ) (htIn_le : T.pl.tIn k ≤ T.pl.t k) {K cC cP BC BP : ℝ}
    (hcP : 0 < cP) (hBC : 0 ≤ BC)
    (hBP : 0 ≤ BP) (hlev : ∀ s ∈ Icc (T.pl.t k) t₁, 0 <
      inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s))
    (hrel : ∀ s ∈ Icc (T.pl.t k) t₁, |inner ℝ (T'.pl.xiN (k + 1) s) (T'.pl.xiN k s)| ≤
      K * inner ℝ (perp (T'.pl.xiN (k + 1) s)) (T'.pl.xiN k s))
    (hnC : ∀ s ∈ Icc (T.pl.t k) t₁, cC ≤ ‖T'.pl.xiN (k + 1) s‖ ∧ ‖T'.pl.xiN (k + 1) s‖ ≤ BC)
    (hnP : ∀ s ∈ Icc (T.pl.t k) t₁, cP ≤ ‖T'.pl.xiN k s‖ ∧ ‖T'.pl.xiN k s‖ ≤ BP) :
    ∀ ℓ, 0 < ℓ → ℓ ≤ cC * cP / Real.sqrt (1 + K ^ 2) / 2 →
      ∀ r, 0 < r → r ≤ 1 → r ≤ cC * cP / Real.sqrt (1 + K ^ 2) / (8 * (BC + BP + 2)) →
        ∀ Te, ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
          ℓ < Evolution.level (Evolution.frameOf T b k pn Te) z := by
  intro ℓ hℓ hℓle r hr hr1 hrle Te s hs z hz
  have htIn1 : T.pl.tIn (k + 1) ≤ s := by simpa [Tower.TowerData.tIn] using hs.1
  have htIn0 : T.pl.tIn k ≤ s := htIn_le.trans hs.1
  obtain ⟨hcX, hpX, hlvl, -⟩ := Evolution.historyOf_reads T T' b k pn Te s htIn1 htIn0
  set m₀ : ℝ := cC * cP / Real.sqrt (1 + K ^ 2) with hm₀
  have hsq : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hfloor : m₀ ≤ Evolution.level (Evolution.frameOf T b k pn Te)
      (Evolution.historyOf T T' b k pn Te s) := by
    rw [hlvl]
    refine le_trans ?_ (Tower.stepFacts_suppliers_aux_level_geom _ _ K (hlev s hs) (hrel s hs))
    rw [hm₀]
    exact div_le_div_of_nonneg_right
        (mul_le_mul (hnC s hs).1 (hnP s hs).1 hcP.le (norm_nonneg _)) hsq.le
  have hzr : ‖z - Evolution.historyOf T T' b k pn Te s‖ ≤ r := by
    rwa [mem_closedBall, dist_eq_norm] at hz
  obtain ⟨hdiff, -⟩ := sfR_reads_s_tr_1_aux_level_ball (BP := BP) (Evolution.frameOf T b k pn Te)
      (Evolution.historyOf T T' b k pn Te s) z hr hr1 hBC (by rw [hcX]; exact (hnC s hs).2)
    (by rw [hpX]; exact (hnP s hs).2) hzr
  have hloss : 2 * r * (BC + BP + 2) ≤ m₀ / 4 := by
    have h2 : r * (8 * (BC + BP + 2)) ≤ m₀ := by
      rw [hm₀]; rwa [le_div_iff₀ (by positivity)] at hrle
    linarith
  have := (abs_sub_le_iff.1 hdiff).2
  linarith

/-- If layer `k + 1` has parameters `pn` with gain `Λ'`, its `ψ₀` and steering are those of `pn`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_psi0_pin {T' : TowerData g κc Pr} {k : ℕ}
    {pn : LayerParams} {Λ' : ℝ}
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' }) : T'.pl.psi0 (k + 1) = pn.psi0 ∧
    (T'.pl.P (k + 1)).steer = pn.steer := by
  unfold Tower.TowerData.psi0 LayerParams.psi0
  rw [hP]
  exact ⟨rfl, rfl⟩

/-- Along a run with stage records, every state within the growth margin `r` of the history has
positive growth read. -/
theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_growth_of_run (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Λ' t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hSR : T.StateRed Cn k)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (Te r : ℝ) (hr : 0 < r)
    (hrG : r ≤ Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k /
      ((T.pl.P k).gammaStar * T.pl.N k * (T.pl.P k).thetaSeed) / 2) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
      0 < Evolution.growthOf (Evolution.frameOf T b k pn Te) z := by
  have hA := hrun.1
  obtain ⟨-, -, -, htIn', -, -, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  intro s hs z hz
  exact sfR_reads_s_tr_1_aux_growth_of_data T T' b k hk pn t₁ htIn' htIn_le
    (stepFacts_suppliers_frame_ring_s_asm_4_aux_growth_path K hK χ₀ hχ η b Cr Cn Cε En T T' k hk c
      pn.β Λ' pn.aPrev t₁ hrun hSR hrec)
    r hr hrG Te s hs z hz

/-- Along a run with stage records, every state within `r` of the history has level above the level
floor of the box. -/
theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_run (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Λ' t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' }) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hψhi : pn.psi0 ≤ 1 / 100)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖)
    (Dlo Dhi KD Te r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrlev : r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) /
      Real.sqrt (1 + (7 / pn.psi0) ^ 2) /
      (8 * (sfRXc pn + sfRXp T k + 2)))
    (hnClo : ∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
      (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).levFloor <
        Evolution.level (Evolution.frameOf T b k pn Te) z := by
  have hA := hrun.1
  obtain ⟨-, -, -, _, -, -, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  obtain ⟨hψeq, -⟩ := stepFacts_suppliers_frame_ring_s_asm_4_aux_psi0_pin hP
  have hψpos : 0 < T'.pl.psi0 (k + 1) :=
    (sfR_book_aux_psi0_pos hSR hκ hk (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K hrun).1
  have hpLo : 0 < pn.psi0 := by rw [← hψeq]; exact hψpos
  obtain ⟨hCrel, -⟩ := stepFacts_suppliers_frame_ring_s_asm_4_aux_childC K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk c pn.β Λ' pn.aPrev t₁
    hrun hSR hκ hrec hpLo le_rfl hψpos (fun _ ↦ ⟨hψeq.ge, by rw [hψeq]; exact hψhi⟩)
  have hK7 : max 1 (7 / pn.psi0) = 7 / pn.psi0 := by
    refine max_eq_right ?_
    rw [le_div_iff₀ hpLo]; linarith
  have hnC : ∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖ ∧
      ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn :=
    fun s hs ↦ ⟨hnClo s hs, (hcov s hs).1⟩
  have hnP : ∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖ ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k :=
    fun s hs ↦ ⟨(hcov s hs).2.2, (hcov s hs).2.1⟩
  have h2 : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hXc : 0 ≤ sfRXc pn := by unfold sfRXc; positivity
  have hψk : 0 < (T.pl.P k).psi0 := by
    have h := (hSR.W3_stretch k hk le_rfl).1
    rcases lt_or_ge 0 (T.pl.psi0 k) with h' | h'
    · exact h'
    · nlinarith [norm_nonneg (T.pl.xiN k (T.pl.t k))]
  have hXp : 0 ≤ sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  have hℓle : sfRLev pn ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) /
      Real.sqrt (1 + (7 / pn.psi0) ^ 2) / 2 :=
    le_of_eq (by unfold sfRLev; ring)
  intro s hs z hz
  change sfRLev pn < _
  exact stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_data_strict T T' b k pn t₁ htIn_le
      (K := 7 / pn.psi0)
    h2 hXc hXp (fun s hs ↦ (hCrel s hs).1) (fun s hs ↦ by rw [← hK7]; exact (hCrel s hs).2) hnC hnP
    (sfRLev pn) hlev hℓle r hr hr1 hrlev Te s hs z hz

/-- Along a run with stage records, every state within `r` of the history has crossing coefficient
strictly between the slope floor and ceiling of the box. -/
theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_reads_of_run (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Λ' t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' }) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hψhi : pn.psi0 ≤ 1 / 100)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖)
    (Dlo Dhi KD Te r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrlev : r ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) /
      Real.sqrt (1 + (7 / pn.psi0) ^ 2) /
      (8 * (sfRXc pn + sfRXp T k + 2)))
    (hrδ1 : 2 * r * (sfRXc pn + sfRXp T k + 2) ≤ sfRLev pn / 8)
    (hrδ2 : sfRXc pn * sfRXp T k * (2 * r * (sfRXc pn + sfRXp T k + 2)) ≤ sfRLev pn ^ 2 / 8)
    (hnClo : ∀ s ∈ Icc (T.pl.t k) t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) s‖) :
    ∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₁ → ∀ s ∈ Icc (T'.pl.ofSlow k sv) t₁,
      ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
        (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).Cfloor <
            Evolution.Cof (Evolution.frameOf T b k pn Te) (T'.pl.psi0 (k + 1)) z ∧
          Evolution.Cof (Evolution.frameOf T b k pn Te) (T'.pl.psi0 (k + 1)) z <
            (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).Chi := by
  have hA := hrun.1
  obtain ⟨-, -, -, _, -, -, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  obtain ⟨hψeq, -⟩ := stepFacts_suppliers_frame_ring_s_asm_4_aux_psi0_pin hP
  obtain ⟨hψpos, hϖ0⟩ :=
    sfR_book_aux_psi0_pos hSR hκ hk (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K hrun
  have hpLo : 0 < pn.psi0 := by rw [← hψeq]; exact hψpos
  obtain ⟨-, -, -, -, htkm, -⟩ := id hrun
  obtain ⟨-, hCpost⟩ := stepFacts_suppliers_frame_ring_s_asm_4_aux_childC K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk c pn.β Λ' pn.aPrev t₁
    hrun hSR hκ hrec hpLo le_rfl hψpos (fun _ ↦ ⟨hψeq.ge, by rw [hψeq]; exact hψhi⟩)
  have hlevAll := stepFacts_suppliers_frame_ring_s_asm_4_aux_level_of_run K hK χ₀ hχ η b Cr Cn Cε En
      T T' k hk pn c Λ' t₁ hrun hP hSR hκ
    hrec hψhi hcov Dlo Dhi KD Te r hr hr1 hrlev hnClo
  have hXc : 0 ≤ sfRXc pn := by unfold sfRXc; positivity
  have hψk : 0 < (T.pl.P k).psi0 := by
    have h := (hSR.W3_stretch k hk le_rfl).1
    rcases lt_or_ge 0 (T.pl.psi0 k) with h' | h'
    · exact h'
    · nlinarith [norm_nonneg (T.pl.xiN k (T.pl.t k))]
  have hXp : 0 ≤ sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  intro sv hsv hsvt s hs z hz
  have hofs : T'.pl.manStart (k + 1) ≤ T'.pl.ofSlow k sv := by
    unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
  have hS : Icc (T'.pl.ofSlow k sv) t₁ ⊆ Ici (T.pl.t k) :=
    fun u hu ↦ (htkm.le.trans hofs).trans hu.1
  have h := sfR_reads_s_tr_1_aux_reads_of_data T T' b k pn htIn_le (Icc (T'.pl.ofSlow k sv) t₁) hS
      hlev hr hr1 hXc
    hXp ⟨hψpos, by rw [hψeq]; linarith⟩ (fun u hu ↦ (hcov u ⟨hS hu, hu.2⟩).1) (fun u hu ↦
      (hcov u ⟨hS hu, hu.2⟩).2.1)
    (hCpost sv hsv hsvt) Te (fun u hu w hw ↦ (hlevAll u ⟨hS hu, hu.2⟩ w hw).le) hrδ1 hrδ2 s hs z hz
  change (1 / 4 : ℝ) < _ ∧ _ < (9 : ℝ)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Along a run with stage records, every state within `r` of the history reads an angle
`steer (κ_c A_grad)^(-1/3)` inside the angle range of the box. -/
theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_psiAtSwitch_of_run (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Λ' t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖)
    (Dlo Dhi KD Te r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hrψ : κc * ((T.pl.P k).thetaSeed * T.pl.N k *
      (r * (sfRXp T k + 2) + 32 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed * (2 * r))) ≤
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) / 10) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ z ∈ closedBall (Evolution.historyOf T T' b k pn Te s) r,
      (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).psiLo ≤
          (T'.pl.P (k + 1)).steer * (κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z) ^
            (-(1 / 3 : ℝ)) ∧
        (T'.pl.P (k + 1)).steer * (κc * Evolution.AgradOf (Evolution.frameOf T b k pn Te) z) ^
          (-(1 / 3 : ℝ)) ≤
          (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).psiHi := by
  have hA := hrun.1
  obtain ⟨_, hP', hN', htIn', _, -, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  have hst : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hrun.2.2.1
  have hθ : 0 ≤ (T'.pl.P (k + 1)).steer := by
    rw [hst]; exact (sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl).le
  have hflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have haLo : 0 < κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) := by positivity
  have haLH : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤
      κc * (Real.exp 0.123 * T.pl.Aflat k) := by
    cas
  have hseed : 0 < (T.pl.P k).thetaSeed := (T.pl.P k).thetaSeed_pos
  have hpark : 0 < (T.pl.P k).thetaPark := (T.pl.P k).thetaPark_pos
  have hG : 0 ≤ 32 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed := by positivity
  have hlever := stepFacts_suppliers_frame_ring_s_asm_4_aux_lever_path K hK χ₀ hχ η b Cr Cn Cε En T
      T' k hk c pn.β Λ' pn.aPrev t₁
    hrun hSR hκ hrec
  have hpath : ∀ s ∈ Icc (T.pl.t k) t₁, T'.pl.ramp k s = 1 ∧ 0 ≤ T'.pl.growth k s ∧
      T'.pl.growth k s ≤ 32 * (T.pl.P k).thetaPark / (T.pl.P k).thetaSeed ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ κc * T'.pl.Agrad k s ∧
      κc * T'.pl.Agrad k s ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := by grind
  intro s hs z hz
  have h := sfR_reads_s_tr_1_aux_psiAtSwitch_of_data T T' b k hk pn t₁ hP' hN' htIn' htIn_le hκ hθ
      haLo haLH hG hpath
    r hr hr1 hrψ Te s hs z hz
  change T.pl.steerSched (k + 1) * (2 * (κc * (Real.exp 0.123 * T.pl.Aflat k))) ^
      (-(1 / 3 : ℝ)) ≤ _ ∧
    _ ≤ T.pl.steerSched (k + 1) *
        (0.9 * (κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k))) ^ (-(1 / 3 : ℝ))
  rw [← hst]
  exact h

/-- The child slope is `ψ₀ ⟪ξ_{k+1}, ξ_k⟫ / ⟪ξ_{k+1}^⊥, ξ_k⟫`. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_childC_eq (T' : TowerData g κc Pr)
    (k : ℕ) (u : ℝ) :
    T'.pl.childC k u = T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) /
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) := by
  unfold Tower.TowerData.childC
  rw [real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_ne (‖T'.pl.xiN k u‖⁻¹) 0 with h0 | h0
  · have hx : T'.pl.xiN k u = 0 := by
      have := inv_eq_zero.1 h0
      exact norm_eq_zero.1 this
    rw [h0, hx]; simp
  · rw [← mul_assoc, mul_comm (T'.pl.psi0 (k + 1)) (‖T'.pl.xiN k u‖⁻¹), mul_assoc,
        mul_div_mul_left _ _ h0]

/-- Bound on the crossing slope `σ_v` of the over-tilt factor at a crossing, from the stretching
rate `K_D` of the wave vectors, the read bounds, the level and the slow rate. -/
private theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_slope_at (T' : TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (t₁ tx : ℝ) (htx : T'.pl.tIn (k + 1) < tx)
    (htk : T'.pl.tIn k ≤ T'.pl.tIn (k + 1)) (htx' : tx ≤ t₁)
    (Rc : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁))
    (hRc : T'.IsKinOnRing (k + 1) t₁ Rc) (hMc : 1 ≤ (T'.pl.P (k + 1)).M)
    (Rp : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁)) (hRp : T'.IsKinOnRing k t₁ Rp)
    (hMp : 1 ≤ (T'.pl.P k).M)
    {KD BC BP ℓ : ℝ} (hKD1 : 1 ≤ KD) (hℓ0 : 0 < ℓ) (hBC : 0 ≤ BC) (hBP : 0 ≤ BP)
    (hU0c : ∀ t ∈ Icc (T'.pl.tIn (k + 1)) t₁, ((T'.nbg (k + 1) t₁).toBackground).U t 0 = 0)
    (hDc : ‖((T'.nbg (k + 1) t₁).toBackground).D tx‖ ≤ KD)
    (hUdc : DifferentiableAt ℝ (((T'.nbg (k + 1) t₁).toBackground).U tx) 0)
    (hU0p : ∀ t ∈ Icc (T'.pl.tIn k) t₁, ((T'.nbg k t₁).toBackground).U t 0 = 0)
    (hDp : ‖((T'.nbg k t₁).toBackground).D tx‖ ≤ KD)
    (hUdp : DifferentiableAt ℝ (((T'.nbg k t₁).toBackground).U tx) 0)
    (hlevt : ℓ ≤ inner ℝ (perp (T'.pl.xiN (k + 1) tx)) (T'.pl.xiN k tx))
    (hBCtx : ‖T'.pl.xiN (k + 1) tx‖ ≤ BC) (hBPtx : ‖T'.pl.xiN k tx‖ ≤ BP)
    (hψ : 0 < T'.pl.psi0 (k + 1)) (hψ' : T'.pl.psi0 (k + 1) ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS k)
    (hCval : |T'.pl.childC k tx| ≤ 7)
    {sv σv : ℝ} (htxdef : tx = T'.pl.ofSlow k sv)
    (hβd : HasDerivWithinAt (fun s ↦
      overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
      σv (Iic sv) sv) :
    |σv| ≤ 1 * (KD + KD) * (BC * BP / ℓ) * (1 + BC * BP / ℓ) / T'.pl.varpiS k * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2 := by
  have hk1 : k + 1 ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have htxp : T'.pl.tIn k < tx := lt_of_le_of_lt htk htx
  have htransport :
      ∀ (m : ℕ) (_ : m ≠ 0) (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₁))
      (_ : T'.IsKinOnRing m t₁ R)
      (_ : 1 ≤ (T'.pl.P m).M) (_ : T'.pl.tIn m < tx)
      (_ : ∀ t ∈ Icc (T'.pl.tIn m) t₁, ((T'.nbg m t₁).toBackground).U t 0 = 0)
      (_ : ‖((T'.nbg m t₁).toBackground).D tx‖ ≤ KD)
      (_ : DifferentiableAt ℝ (((T'.nbg m t₁).toBackground).U tx) 0),
      HasDerivWithinAt (T'.pl.xiN m)
        (-(ContinuousLinearMap.adjoint (((T'.nbg m t₁).toBackground).D tx) (T'.pl.xiN m tx)))
        (Iic tx) tx ∧
      ‖-(ContinuousLinearMap.adjoint (((T'.nbg m t₁).toBackground).D tx) (T'.pl.xiN m tx))‖ ≤
        KD * ‖T'.pl.xiN m tx‖ := by
    intro m hm R hR hM htm hU0all' hDb hUd
    have htI : tx ∈ Icc (T'.pl.tIn m) t₁ := ⟨htm.le, htx'⟩
    have hU0all : ∀ s ∈ Icc ((T'.nbg m t₁).toBackground).tIn ((T'.nbg m t₁).toBackground).τ,
        ((T'.nbg m t₁).toBackground).U s 0 = 0 :=
      fun s hs ↦ hU0all' s hs
    have hLv := Analysis.LA6_linVec (T'.pl.P m).M (T'.pl.P m).M hM hM ((T'.nbg m t₁).toBackground).U
      (Icc ((T'.nbg m t₁).toBackground).tIn ((T'.nbg m t₁).toBackground).τ) hU0all R.Xt
        R.phase.solves tx htI
    rw [linField_jacobianAtZero_eq_neg_adjoint ((T'.nbg m t₁).toBackground) tx hUd] at hLv
    have hxi : ∀ u ∈ Icc (T'.pl.tIn m) t₁, T'.pl.xiN m u = Analysis.Poly.linVec (R.Xt u) := by
      intro u hu
      have hX : T'.pl.X m u = Analysis.Poly.eval (R.Xt u) := by
        funext x; exact (hR.X_eq u hu x).symm
      conv_rhs => rw [← Analysis.D3_1_jet_eval (T'.pl.P m).M (R.Xt u)]
      rw [Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
      simp [Tower.TowerData.xiN, hX, hm]
    have hnhds : Icc (T'.pl.tIn m) t₁ ∈ nhdsWithin tx (Iic tx) :=
      Filter.mem_of_superset (Icc_mem_nhdsLE htm) (Icc_subset_Icc_right htx')
    refine ⟨?_, ?_⟩
    · have h : HasDerivWithinAt (T'.pl.xiN m)
          (-(ContinuousLinearMap.adjoint (((T'.nbg m t₁).toBackground).D tx) (T'.pl.xiN m tx)))
          (Icc ((T'.nbg m t₁).toBackground).tIn ((T'.nbg m t₁).toBackground).τ) tx :=
        (hLv.congr (fun u hu ↦ hxi u hu) (hxi tx htI)).congr_deriv (by rw [hxi tx htI])
      exact h.mono_of_mem_nhdsWithin hnhds
    · rw [norm_neg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hDb (norm_nonneg _)
  obtain ⟨hξ, hξ'⟩ := htransport (k + 1) hk1 Rc hRc hMc htx hU0c hDc hUdc
  obtain ⟨hη, hη'⟩ := htransport k hk0 Rp hRp hMp htxp hU0p hDp hUdp
  obtain ⟨C', hC, hb⟩ := Tower.childC_deriv_bound (s := Iic tx) (T'.pl.psi0 (k + 1)) ℓ KD KD hξ hη
      hlevt hℓ0 hξ' hη' hψ.le
  have hCfun : T'.pl.childC k = fun u ↦
      T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u) (T'.pl.xiN k u) /
      inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) :=
        funext fun u ↦ stepFacts_suppliers_frame_ring_s_asm_4_aux_childC_eq T' k u
  have hC1 : HasDerivWithinAt (T'.pl.childC k) C' (Iic tx) tx := by rw [hCfun]; exact hC
  have hq : ‖T'.pl.xiN (k + 1) tx‖ * ‖T'.pl.xiN k tx‖ / ℓ ≤ BC * BP / ℓ :=
    div_le_div_of_nonneg_right (mul_le_mul hBCtx hBPtx (norm_nonneg _) hBC) hℓ0.le
  have hq0 : 0 ≤ ‖T'.pl.xiN (k + 1) tx‖ * ‖T'.pl.xiN k tx‖ / ℓ :=
    div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hℓ0.le
  have hKC0 : 0 ≤ 1 * (KD + KD) * (BC * BP / ℓ) * (1 + BC * BP / ℓ) := by positivity
  have hC'' : |C'| ≤ 1 * (KD + KD) * (BC * BP / ℓ) * (1 + BC * BP / ℓ) := by
    refine hb.trans ?_
    have h3 : T'.pl.psi0 (k + 1) * (KD + KD) ≤ 1 * (KD + KD) := by
      have : T'.pl.psi0 (k + 1) ≤ 1 := hψ'.trans (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact mul_le_mul (mul_le_mul h3 hq hq0 (by positivity)) (by linarith) (by linarith)
      (mul_nonneg (by positivity) (hq0.trans hq))
  have hC1' : HasDerivWithinAt (T'.pl.childC k) C'
      (Iic (T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k))
      (T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k) := by
    have e' : tx = T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k := htxdef
    rw [← e']; exact hC1
  have hCval' : |T'.pl.childC k (T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k)| ≤ 7 := by
    have e' : tx = T'.pl.manStart (k + 1) + sv / T'.pl.varpiS k := htxdef
    rw [← e']; exact hCval
  exact Tower.stepFacts_suppliers_aux_slope_core (C := T'.pl.childC k)
      (t₀ := T'.pl.manStart (k + 1))
      (ϖ := T'.pl.varpiS k)
    hϖ hψ hψ' hKC0 (by norm_num : (0 : ℝ) ≤ 7) hC1' hC'' hCval' hβd

/-- Along a run with stage records, the slope of the over-tilt factor at every crossing before `t₁`
lies in the slope range of the box. -/
theorem stepFacts_suppliers_frame_ring_s_asm_4_aux_slope_of_run (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ)
    (T T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k) (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Λ' t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁)
    (hP : T'.pl.P (k + 1) = { pn with Λ := Λ' }) (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s)
    (htk1 : T.pl.t k ≤ t₁)
    (hψhi : pn.psi0 ≤ 1 / 100)
    (hcov : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.pl.xiN (k + 1) s‖ ≤ sfRXc pn ∧
      ‖T'.pl.xiN k s‖ ≤ sfRXp T k ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k s‖)
    (Dlo Dhi KD Te : ℝ) (hKD1 : 1 ≤ KD) (hMp : 1 ≤ (T.pl.P k).M) (hMn : 1 ≤ pn.M)
    (hϖlo : 0 < sfRVarpiLo T k pn)
    (hϖwin : T'.pl.manStart (k + 1) ≤ t₁ → sfRVarpiLo T k pn ≤ T'.pl.varpiS k ∧
      T'.pl.varpiS k ≤ sfRVarpiHi T k pn)
    (hDc : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ KD)
    (hDp : ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg k t₁).D t‖ ≤ KD ∧
      DifferentiableAt ℝ ((T'.nbg k t₁).U t) 0)
    (hU0p : ∀ t ∈ Icc (T'.pl.tIn k) t₁, (T'.nbg k t₁).U t 0 = 0)
    (hUc : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
      DifferentiableAt ℝ ((T'.nbg (k + 1) t₁).U t) 0) :
    ∀ sv σv : ℝ, Evolution.Crossed T' k sv → T'.pl.ofSlow k sv ≤ t₁ →
      HasDerivWithinAt (fun s ↦
        overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (T'.pl.childC k (T'.pl.ofSlow k s)))
        σv (Iic sv) sv →
      (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).sigLo ≤ σv ∧
        σv ≤ (sfRBox T k Dlo Dhi (sfRCSig T k pn KD) (sfRLev pn) (1 / 4) 9 Te).sigHi := by
  have hA := hrun.1
  obtain ⟨_, hP', _, htIn', _, -, -, htIn_le⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_agree hk hA hSR
  obtain ⟨hψeq, -⟩ := stepFacts_suppliers_frame_ring_s_asm_4_aux_psi0_pin hP
  obtain ⟨hψpos, hϖ0⟩ :=
    sfR_book_aux_psi0_pos hSR hκ hk (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K hrun
  have hpLo : 0 < pn.psi0 := by rw [← hψeq]; exact hψpos
  obtain ⟨-, -, -, -, htkm, -⟩ := id hrun
  obtain ⟨hCrel, hCpost⟩ :=
    stepFacts_suppliers_frame_ring_s_asm_4_aux_childC K hK χ₀ hχ η b Cr Cn Cε En T T' k hk c
        pn.β Λ' pn.aPrev t₁
    hrun hSR hκ hrec hpLo le_rfl hψpos (fun _ ↦ ⟨hψeq.ge, by rw [hψeq]; exact hψhi⟩)
  have hK7 : max 1 (7 / pn.psi0) = 7 / pn.psi0 := by
    refine max_eq_right ?_
    rw [le_div_iff₀ hpLo]; linarith
  have htInc : T'.pl.tIn (k + 1) = T.pl.t k := (hA.pl.times k le_rfl).1
  have hMc : 1 ≤ (T'.pl.P (k + 1)).M := by
    have : (T'.pl.P (k + 1)).M = pn.M := by unfold LayerParams.M; rw [hP]
    rw [this]; exact hMn
  have hMp' : 1 ≤ (T'.pl.P k).M := by rw [hP']; exact hMp
  have hXc : 0 ≤ sfRXc pn := by unfold sfRXc; positivity
  have hψk : 0 < (T.pl.P k).psi0 := by
    have h := (hSR.W3_stretch k hk le_rfl).1
    rcases lt_or_ge 0 (T.pl.psi0 k) with h' | h'
    · exact h'
    · nlinarith [norm_nonneg (T.pl.xiN k (T.pl.t k))]
  have hXp : 0 ≤ sfRXp T k := by unfold sfRXp; positivity
  have hlev : 0 < sfRLev pn := by unfold sfRLev; positivity
  intro sv σv hsv hsvt hβd
  set tx : ℝ := T'.pl.ofSlow k sv with htxdef
  have hofs : T'.pl.manStart (k + 1) ≤ tx := by
    rw [htxdef]; unfold Tower.TowerData.ofSlow; exact le_add_of_nonneg_right
        (div_nonneg hsv.1.le hϖ0)
  have hman : T'.pl.manStart (k + 1) ≤ t₁ := hofs.trans hsvt
  have htk1' : T.pl.t k < t₁ := lt_of_lt_of_le htkm hman
  have ht1 : t₁ ∈ Icc (T.pl.t k) t₁ := ⟨htk1, le_rfl⟩
  have hchild := sfR_rec_aux_childStretch K hK χ₀ hχ η b Cr Cε En T T' k t₁ (hrec t₁ ht1) htk1'
  obtain ⟨-, -, hpde, -, -, -, hp49, -⟩ := hrec t₁ ht1
  have hstc : T'.StagePDEAtRing Cr (k + 1) t₁ := (hp49 htk1').1
  obtain ⟨Rc, hRc, -⟩ := hstc
  have hstp : T'.StagePDEAtRing Cr k t₁ := (hpde k hk le_rfl).1
  obtain ⟨Rp, hRp, -⟩ := hstp
  have hϖlo' := (hϖwin hman).1
  have hϖ : 0 < T'.pl.varpiS k := hϖlo.trans_le hϖlo'
  have htx : T'.pl.tIn (k + 1) < tx := by linarith
  have htxI : tx ∈ Icc (T.pl.t k) t₁ := ⟨by rw [← htInc]; exact htx.le, hsvt⟩
  have htkk : T'.pl.tIn k ≤ T'.pl.tIn (k + 1) := by rw [htIn', htInc]; exact htIn_le
  have h2 : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : 0 < Real.sqrt (1 + (7 / pn.psi0) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hlevt : sfRLev pn ≤ inner ℝ (perp (T'.pl.xiN (k + 1) tx)) (T'.pl.xiN k tx) := by
    refine le_trans ?_ (Tower.stepFacts_suppliers_aux_level_geom _ _ (7 / pn.psi0) (hCrel tx htxI).1
        (by rw [← hK7]; exact (hCrel tx htxI).2))
    have hcl : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN (k + 1) tx‖ :=
      (hchild tx (by rw [htInc]; exact htxI)).1
    have hpl : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN k tx‖ := (hcov tx htxI).2.2
    calc sfRLev pn ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) /
          Real.sqrt (1 + (7 / pn.psi0) ^ 2) := by
          unfold sfRLev
          rw [div_le_div_iff₀ (by positivity) hsq]
          nlinarith [mul_pos h2 h2, hsq]
      _ ≤ ‖T'.pl.xiN (k + 1) tx‖ * ‖T'.pl.xiN k tx‖ / Real.sqrt (1 + (7 / pn.psi0) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul hcl hpl h2.le (norm_nonneg _)) hsq.le
  have hCval : |T'.pl.childC k tx| ≤ 7 := by grind
  obtain ⟨hDptx, hUdp⟩ := hDp tx htxI
  obtain ⟨_, hUdc⟩ := hUc htk1' tx htxI
  have hslope := stepFacts_suppliers_frame_ring_s_asm_4_aux_slope_at T' k hk t₁ tx htx htkk hsvt Rc
      hRc hMc Rp hRp hMp' hKD1 hlev hXc hXp
    (fun t ht ↦ (hUc htk1' t (by rw [← htInc]; exact ht)).1) (hDc htk1' tx htxI) hUdc
    hU0p hDptx hUdp hlevt (hcov tx htxI).1 (hcov tx htxI).2.1 hψpos (by rw [hψeq]; exact hψhi) hϖ
      hCval (sv := sv) rfl hβd
  have hnum0 : 0 ≤ (KD + KD) * (sfRXc pn * sfRXp T k / sfRLev pn) *
      (1 + sfRXc pn * sfRXp T k / sfRLev pn) := by
    positivity
  have hCsig : 1 * (KD + KD) * (sfRXc pn * sfRXp T k / sfRLev pn) *
      (1 + sfRXc pn * sfRXp T k / sfRLev pn) / T'.pl.varpiS k * (4 / 3) +
      7 * (Real.exp (-4) / flatZ) * 2 ≤ sfRCSig T k pn KD := by
    unfold sfRCSig
    rw [one_mul]
    have h := div_le_div_of_nonneg_left hnum0 hϖlo hϖlo'
    linarith [h]
  have habs := hslope.trans hCsig
  change -sfRCSig T k pn KD ≤ σv ∧ σv ≤ sfRCSig T k pn KD
  exact abs_le.1 habs

/-- A run that has not landed by `t₀ > t_k` has `t₀ ≤ t_k + 1.09/σ_{k-1} + 3.7/sfRVarpiLo`. -/
theorem stepFactsR_suppliers_aux_tlen (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (Cr Cn Cε En : ℝ → ℝ) (b : RingBaseParams g) {T : TowerData g κc Pr} {k : ℕ}
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pn : LayerParams) (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (c : Tower.ControlMember Tower.flatScheme) {T' : TowerData g κc Pr} {t₀ : ℝ}
    (hlt : T.pl.t k < t₀)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₀)
    (hrc : ∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T
      T' k s ∧ StageCarried Cn T T' k s)
    (hnl : Evolution.NotLandedBefore T' k c t₀) :
    t₀ ≤ T.pl.t k + 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / sfRVarpiLo T k pn := by
  have hk : 1 ≤ k := hSR.hk
  have hkt : T.pl.t k ≤ t₀ := hlt.le
  have hmono' : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k :=
    sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
  have htk : 0 < T.pl.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rw [hSR.t_zero] at this; exact this
  have h0 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; rw [Nat.sub_self, hSR.t_zero]
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  set ϖlo : ℝ := sfRVarpiLo T k pn with hϖdef
  have hϖlo0 : 0 < ϖlo := by rw [hϖdef]; unfold sfRVarpiLo; rw [hpns]; positivity
  have htkm : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hsm : ContDiffOn ℝ ∞ T'.pl.ψ (Icc 0 t₀) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiffAt : ∀ u, T.pl.t k < u → u < t₀ → DifferentiableAt ℝ T'.pl.ψ u := fun u hu hut ↦
    (hsm.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (htk.trans hu) hut)
  obtain ⟨⟨-, -⟩, hψlo, hψhi⟩ := sfR_book_aux_psi_box hSR hκ _ K pn hrun hpns hpa
    (psiLo := 0) (psiHi := 1) (by positivity)
      ((sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num))
  have hψpos : 0 < T'.pl.psi0 (k + 1) := lt_of_lt_of_le (by positivity) hψlo
  have hψsmall : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψhi.trans (sfR_book_aux_psiHi_exp hk hSR hκ)
  have hψ' : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hdich : ∀ t' ∈ Ico (T'.pl.manStart (k + 1)) t₀, 0 < T'.pl.varpiS k →
      (∀ s' ∈ Icc 0 (T'.pl.slow k t'),
          overTilt (T'.pl.psi0 (k + 1)) (flatControl s') (T'.pl.childC k (T'.pl.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t') := by
    intro t' ht' hϖ
    have hlt' : T.pl.t k < t' := lt_of_lt_of_le htkm ht'.1
    have hrun' := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₀ t' hrun hmono' h0
        ⟨hlt'.le, ht'.2.le⟩ (hdiffAt t' hlt' ht'.2)
    exact Evolution.cross_dichotomy K hK χ₀ hχ η T T' b k hk pn c t' hrun' hmono hψpos hψ' hϖ t'
        ⟨ht'.1, le_rfl⟩
      (fun t'' ht'' ↦
        (Tower.stepFacts_suppliers_aux_sd_level
          (hrc t'' ⟨ht''.1, ht''.2.trans ht'.2.le⟩).1.2.1).ne')
  have hϖ : T'.pl.manStart (k + 1) < t₀ → ϖlo ≤ T'.pl.varpiS k := by
    intro hms
    have hAflat' : T'.pl.Aflat k = T.pl.Aflat k :=
      ((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono).1 k
        le_rfl).2.2.2.2.1
    have hAw := sfR_rec_aux_Awindow (hrc _ ⟨htkm.le, hms.le⟩).1 (T'.pl.manStart (k + 1))
        ⟨htkm.le, le_rfl⟩
    exact (sfR_book_aux_varpi hSR hκ hψlo hψhi hAflat' hAw (varpiLo := ϖlo)
        (varpiHi := sfRVarpiHi T k pn)
      (by rw [hϖdef]; unfold sfRVarpiLo; rw [hpns]) (by unfold sfRVarpiHi; rw [hpns])).1
  have hap :=
    (sfR_rec_aux_apriori hk c t₀ ϖlo hϖlo0 hkt htkm (fun s hs ↦
        (hrc s ⟨hs.1, hs.2.le⟩).1.2.1) hnl hϖ hdich).1
  linarith

end Chain
end Tower
end EulerBlowup.Ring
