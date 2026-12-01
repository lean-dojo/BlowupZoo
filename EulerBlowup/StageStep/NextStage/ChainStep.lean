/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.Velocities.FrozenWave
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.StageStep.NextStage.ChainPde
import EulerBlowup.StageStep.NextStage.ChainStep.Intervals
import EulerBlowup.StageStep.NextStage.DressedManoeuvre
import EulerBlowup.StageStep.NextStage.ManoeuvreLaws.Laws

public import EulerBlowup.StageStep.NextStage.ChainStep.Records

/-!
# The ring chain step

`theoremHR_chain_at` is the chain step of the bootstrap: if the carried facts hold on `[t k, ts)`,
then the records and the carried facts hold at `ts`, and the carried facts extend to
`[ts, ts + ε)`. The smallness conditions `ChainAtTimeHyps` and the records along the step are in
`EulerBlowup.StageStep.NextStage.ChainStep.Records`, and the elementary facts about functions on
intervals and the seed direction of a new layer in
`EulerBlowup.StageStep.NextStage.ChainStep.Intervals`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The ring chain step. Under the chain hypotheses and the time conditions at `ts`, if the carried
facts and `GwClause` hold on `[t k, ts)`, then at `ts` the stage records, the carried facts, the
Theorem R inputs, the exit and window facts, the dressed manoeuvre with its error bounds, the
growing-layer property and the child growth bounds hold. Moreover the carried facts and `GwClause`
extend to `[ts, ts + ε)` for some `ε > 0`. -/
theorem theoremHR_chain_at (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts ρ LO LI μB : ℝ)
    (hchain : ChainAtHyps K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ ρ LO LI μB)
    (htime : ChainAtTimeHyps Cn Cε k T' ts) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hpark : Tower.StageCond T.pl T'.pl k (T.pl.t k) ∧ StageCarried Cn T T' k (T.pl.t k) ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) ∧
      T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k))
    (hweak : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k Λnext s) :
    StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k ts ∧
    StageCarried Cn T T' k ts ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) ts ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k ts ∧
      (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
        Kc k c βnext Λnext aPrevNext ts Cn Cε Cring εring ∧
        ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
      StageExitRing T k T' ts ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m ts) ∧
      (T'.pl.manStart (k + 1) ≤ ts → DressedManoeuvreRing T' k ts t₁) ∧
      (T'.pl.manStart (k + 1) ≤ ts →
        ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
          0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
          |T'.pl.realEta k s'| ≤ 1e-10) ∧
      (T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k ts) ∧
      (T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
        0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
          T'.pl.growth (k + 1) u) ∧
      (∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext) ∧
        StageWindowRing T k T' ts ∧
        (T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
          |(T'.nbg (k + 1) ts).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
          |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc) ∧
      GwClause T T' k Λnext ts ∧
      (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cn T T' k s ∧
        GwClause T T' k Λnext s) := by
  obtain ⟨hD, hNR, hrun, hB', hreg, hlam, hpa, hcwtOld, hlen, hgrowOf, -, hmuS_of, -, -, -, hhalf,
      hhalfExc, henf, hthrEn, hthrCd, hlogN4,
    hCrCn, hCr, hthrCn, -, -, -, -, -, -, -, hLO0, hLI0, hLO, _, -, -, hSt, hSn, -, -, -, -, -,
      hψmono, hγ, hlife, hthrvlR, _,
    hcoreCn, hstJ, hera, -, hsteer, hcontG, -, hhess1_of, hmu_of, hthrE, hthrM', hthrConj, hthrκ,
      hthrκP, hμthrP, hthrNcr, hthrNcrAbs, -, -,
    -, hslackCn, -, -, -, hbase0_of, -, -, hhess_of, hhessC_of, -⟩ := id hchain
  obtain ⟨hthrM, -, -, -⟩ := id htime
  have hκ : 0 < κc := hD.kpos
  have hk1 : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  obtain ⟨hA, -, -, hkt₁, hkms, -, -, -, -, -, -, -, hsmooth, ⟨hdiffk, hdifft₁, -⟩,
      hprop, -, -, hreal, hnk, -⟩ := id hrun
  have hAp := hA.pl
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAp hSR.t_mono
  have htk' : T'.pl.t k = T.pl.t k := (hsc1 k le_rfl).1
  have ht00 : T.pl.t 0 = 0 := hSR.t_zero
  have hleT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have ht0 : 0 ≤ T.pl.t k := by rw [← ht00]; exact hleT 0 k (Nat.zero_le _) le_rfl
  have htle : ∀ j, j ≤ k → T'.pl.t j ≤ T.pl.t k := fun j hj ↦ by
    rw [(hsc1 j hj).1]; exact hleT j k hj le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k := fun m hm ↦ by
    change T'.pl.t (m - 1) ≤ T.pl.t k; exact htle (m - 1) (by omega)
  have hkinT : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₁), T'.IsKinOnRing m t₁ R := by
    intro m h1 hm
    obtain ⟨R, hK, -⟩ := hreal m h1 hm
    exact ⟨R, hK⟩
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    change (T'.pl.P (k + 1)).psi0 = _
    unfold LayerParams.psi0
    rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1]
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 :=
    (psi0_next_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa)
      (hCr := hCr) (hψpin := hψpin)).2.1
  obtain ⟨hψ0pos, hψ800, -⟩ := psi0_sq_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa)
    (hCr := hCr) (hψpin := hψpin)
  have hNst : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j h1 hj
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · rw [(hsc1 j (by omega)).2.2.1, (hsc1 j (by omega)).2.2.2.1]; exact hD.thr j h1 (by omega)
    · obtain rfl : j = k + 1 := by omega
      rw [hrun.2.1, show T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N by simp [Tower.TowerData.N]]
      exact hlam.1
  have hgposG : ∀ (G : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 < T'.gaugeL G j := by
    intro G j h1 hj
    have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
    have hNj : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
    have he : Real.exp 1 ≤ (T'.pl.P j).N :=
      (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβ.1).trans (hNj ▸ hNst j h1 hj)) hβ.1 hβ.2).1
    have hlog : 0 < Real.log (T'.pl.P j).N :=
      Real.log_pos ((Real.one_lt_exp_iff.2 one_pos).trans_le he)
    change 0 < (T'.pl.P j).gauge (G (T'.pl.P j).β)
    unfold LayerParams.gauge
    exact Real.rpow_pos_of_pos hlog _
  have hσk1 : 1 ≤ k → 0 < T.pl.sigmaFlat (k - 1) :=
    fun _ ↦ Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega)))
  have hlogN : 0 ≤ Real.log (T'.pl.N (k + 1)) := by
    have he : Real.exp 1 ≤ T'.pl.N (k + 1) := by
      have : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by simp [Tower.TowerData.N]
      rw [this]; exact hlam.2.2.2.1
    exact Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans he)
  have hrunAt : ∀ w ∈ Icc (T.pl.t k) ts, T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T'
      k c βnext Λnext aPrevNext w := fun w hw ↦
    Tower.isPartialRun_restrict_Icc K hK χ₀ hχ η T T' b k c t₁ hrun hSR.t_mono.monotoneOn ht00 w
      ⟨hw.1, hw.2.trans hts.2⟩
  have hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1 :=
    psiDot_le_one_of_carried (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (w := ts) (hw := hts)
      (hrate := fun s hs ↦ (hweak s hs).1.1.2.1)
  have hmonoF : ∀ {a w : ℝ}, 0 ≤ a → w ≤ t₁ → a * (w - T.pl.t k) ≤ a * (t₁ - T.pl.t k) :=
    fun ha hw ↦
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hεTk : 0 ≤ T'.epsJRing Cε k := by
    unfold Tower.TowerData.epsJRing
    split_ifs <;> exact mul_nonneg (Real.rpow_pos_of_pos
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl _) _).le
      (hgposG Cε _ (by omega) (by omega)).le
  have hSd0 : 0 ≤ 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hgposG Cr k hk1 (by omega)).le 3))
      (Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k) _).le
  have hεT0 : 0 ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
      (-2 + 9 / 4 * (T'.pl.P k).β) :=
    add_nonneg (mul_nonneg hεTk (Real.sqrt_nonneg _)) hSd0
  have hεN0 : 0 ≤ 2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
      T'.pl.sigmaFlat k +
      16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β) :=
    add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k) _).le)
      (Real.sqrt_nonneg _)) hSd0
  have hγk : 0 ≤ (T'.pl.P k).gammaStar := by
    unfold LayerParams.gammaStar
    exact (div_pos (by norm_num) ((show 0 < (T'.pl.P (k + 1)).psi0 from hψ0pos).trans_le hψmono)).le
  have hStS : ∀ w ∈ Icc (T.pl.t k) t₁, _ := fun w hw ↦
    (mul_le_mul_of_nonneg_right (hmonoF hεT0 hw.2) hγk).trans hSt
  have hSnS : ∀ w ∈ Icc (T.pl.t k) t₁, _ := fun w hw ↦
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hmonoF hεN0 hw.2) (by linarith)) hγk).trans hSn
  have heraS : ∀ w ∈ Icc (T.pl.t k) t₁, w - T.pl.t k ≤ T.pl.varsigma k := fun w hw ↦ by
    linarith [hw.2]
  have helS : ∀ w ∈ Icc (T.pl.t k) ts, T'.pl.manStart (k + 1) ≤ w →
      (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8 :=
    fun w hw hms ↦ (mul_le_mul_of_nonneg_right (by linarith [hw.2])
      (mul_nonneg hψ0pos.le (Real.sqrt_nonneg _))).trans (helapsed (hms.trans hw.2))
  have hϖ0 : 0 ≤ T'.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψ0pos.le (Real.sqrt_nonneg _)
  have hovS : ∀ w, w ≤ ts → ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv →
      T'.pl.slow k w ≤ sv + c.D + 1 / 20 := fun w hw sv hx ↦ by
    have : T'.pl.slow k w ≤ T'.pl.slow k ts := by
      unfold Tower.TowerData.slow
      have := mul_le_mul_of_nonneg_left (show w - T'.pl.manStart (k + 1) ≤
          ts - T'.pl.manStart (k + 1) by linarith) hϖ0
      unfold Tower.TowerData.varpiS at this; linarith
    exact this.trans (hov sv hx)
  have hΩpark : T'.pl.Omega k (T.pl.t k) = 0 := by
    obtain ⟨tv, -, -, -, -, -, hw, -⟩ := hD.state.2.birth k hk1 le_rfl
    have htInk : T'.pl.tIn k = T.pl.tIn k := by
      change T'.pl.t (k - 1) = T.pl.t (k - 1); exact (hsc1 (k - 1) (by omega)).1
    have hw' : T'.pl.whatD k (T.pl.t k) = 0 := by
      unfold Tower.TowerData.whatD
      rw [htInk,
          (hAp.kin k le_rfl (T.pl.tIn k) (hleT (k - 1) k (by omega) le_rfl) (T.pl.t k) le_rfl).2]
      exact hw
    simp [Tower.TowerData.Omega, show k ≠ 0 by omega, hw']
  have hψnext := chainAt_psi0_next_inv_le (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hlam := hlam) (hpa := hpa) (hCr := hCr)
    (hγ := hγ) (hk1 := hk1)
  have pre : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s), _ :=
    fun w hw hcarW ↦
      chainR_pde_pre (hD := hD) (hNR := hNR) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hlam := hlam)
        (hcwtOld := fun m h1 hm u hu ↦ hcwtOld m h1 hm u ⟨hu.1, hu.2.trans (hw.2.trans hts.2)⟩)
        (hlen := hlen)
        (ts := w) (hts := ⟨hw.1, hw.2.trans hts.2⟩)
        (hbase0 := hbase0_of w ⟨hw.1, hw.2.trans hts.2⟩ hcarW) (hreg := hreg) (hψnext := hψnext)
        (hγ := hγ) (hlife := hlife w ⟨hw.1, hw.2.trans hts.2⟩) (hthrvlR := hthrvlR)
        (hcoreCn := hcoreCn) (hCrCn := hCrCn) (hthrCn := hthrCn)
        (helapsed := helS w hw) (hhalf := hhalf) (hhalfExc := hhalfExc) (henf := henf)
        (hthrEn := hthrEn) (hthrCd := hthrCd) (hlogN4 := hlogN4)
        (hψwin := ⟨hψ0pos, hψ100⟩) (hstJ := hstJ) (hthrκP := hthrκP) (hμthrP := hμthrP)
        (hcar := hcarW)
  have preRows : ∀ w (_ : w ∈ Icc (T.pl.t k) ts) (_ : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s),
      ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u :=
    fun w hw hcarW u hu ↦
      have hP := pre u ⟨hu.1, hu.2.trans hw.2⟩ (fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu.2⟩)
      ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  have hG1 : T'.pl.growth (k + 1) (T.pl.t k) = 1 := by
    have htIn : T'.pl.tIn (k + 1) = T.pl.t k := htk'
    obtain ⟨-, -, hcl⟩ := hprop (k + 1) (by omega) le_rfl
    have hR1 : T'.pl.Rhat (k + 1) (T.pl.t k) (T.pl.t k) = 1 :=
      (Tower.chain_open_aux_cocycle fun s hs t' ht' ↦
        ⟨(hcl s hs t' ht').2.2.1, (hcl s hs t' ht').2.2.2⟩).1 (T.pl.t k)
        (by rw [htIn]; exact ⟨le_rfl, hkt₁⟩)
    unfold Tower.TowerData.growth; rw [htIn, hR1]; simp [e]
  have hΛ0 : 0 ≤ Λnext := by
    have hN : Real.exp 1 ≤ (T'.pl.P (k + 1)).N := hlam.2.2.2.1
    have hmb : 0 < ((T'.pl.P (k + 1)).m0 : ℝ) + (T'.pl.P (k + 1)).β := by
      have := (T'.pl.P (k + 1)).β_pos; positivity
    unfold Layer.LayerParams.N at hN
    rw [Real.exp_le_exp, le_div_iff₀ hmb, one_mul] at hN
    rw [← hrun.2.2.2.2.2.2.1]; linarith
  have gposOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u := by
    intro w hw
    have hhalf : ∀ u ∈ Icc (T.pl.t k) w, (1 / 2 : ℝ) ≤ T'.pl.growth (k + 1) u := by
      rcases eq_or_lt_of_le hw.1 with h0 | htkw
      · intro u hu; rw [le_antisymm (hu.2.trans_eq h0.symm) hu.1, hG1]; norm_num
      · exact ge_on_Icc_of_forall_lt htkw (hcontG.mono (Icc_subset_Icc_right (hw.2.trans hts.2)))
          (fun s hs hsw u hu ↦ ((hweak s ⟨hs, hsw.trans_le hw.2⟩).2.1 u hu).le)
    exact fun u hu ↦ lt_of_lt_of_le (by norm_num) (hhalf u hu)
  have gcapOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w,
      T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤ 32 * (T'.pl.P (k + 1)).thetaPark := by
    intro w hw
    have hΛeq : (T'.pl.P (k + 1)).Λ = Λnext := hrun.2.2.2.2.2.2.1
    have hcap : ∀ u ∈ Icc (T.pl.t k) w, T'.pl.growth (k + 1) u ≤ 2 * Real.exp Λnext := by
      rcases eq_or_lt_of_le hw.1 with h0 | htkw
      · intro u hu
        rw [le_antisymm (hu.2.trans_eq h0.symm) hu.1, hG1]
        have : (1 : ℝ) ≤ Real.exp Λnext := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 hΛ0
        linarith
      · exact le_on_Icc_of_forall_lt_cap htkw
            (hcontG.mono (Icc_subset_Icc_right (hw.2.trans hts.2)))
          (fun u hu ↦ (hweak u ⟨hu.1, hu.2.trans_le hw.2⟩).2.2 u ⟨hu.1, le_rfl⟩)
    intro u hu
    exact ampBound32_of_growth_le_exp (T'.pl.P (k + 1)) (T'.pl.growth (k + 1) u) 2 (by norm_num)
        (by rw [hΛeq]; exact hcap u hu)
  have hμall : ∀ s ∈ Icc (T.pl.t k) ts,
      ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ) := by
    intro s hs
    change ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.pl.tIn (k + 1)) s)
    rcases eq_or_lt_of_le hs.1 with h0 | htks
    · have htIn : T'.pl.tIn (k + 1) = s := htk'.trans h0
      rw [htIn, Set.Icc_self]; exact continuousOn_singleton _ _
    · exact (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext
          s (hrunAt s hs)
        (hreg.mono (hs.2.trans hts.2)) (k + 1) (by omega) le_rfl
        (lt_of_le_of_lt (htin (k + 1) le_rfl) htks)).2.1
  have hexcPre : ∀ u ∈ Icc 0 (T.pl.t k), T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1 := by
    intro u hu
    have hAg := hrun.1
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc1 1 hk1).2.2.1
    have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc1 1 hk1).2.2.2.1
    have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
    have hg1 : T'.gaugeL (excLetter En) 1 = T.gaugeL (excLetter En) 1 := by
      unfold TowerData.gaugeL; rw [hP1]
    have hxd : ∀ v, v ≤ T.pl.t k → T'.xcDot v = T.xcDot v := by
      intro v hv
      rcases lt_or_eq_of_le hv with hlt | heq'
      · unfold TowerData.xcDot nodeVel
        have hev : T'.xc =ᶠ[nhds v] T.xc :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v' hv' ↦ hAg.site v' (le_of_lt hv')
        exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq (hAg.site v hv)
      · rw [heq']; exact hAg.site_deriv
    have hI : T'.dTot 0 u = T.dTot 0 u := by
      unfold Tower.TowerData.dTot
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hu.1] at hv
      show ‖T'.xcDot v‖ = ‖T.xcDot v‖
      rw [hxd v (hv.2.trans hu.2)]
    rw [hI, hN1, hβ1, hg1]
    exact hD.excStrict u hu
  have mkCtx : ∀ w (_ : w ∈ Icc (T.pl.t k) ts) (_ : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s),
      RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b
        T T' k βnext Λnext aPrevNext c t₁ w k := by
    intro w hw hcarW
    have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
    have hP := pre w hw hcarW
    obtain ⟨hburn, hrampE, hcore⟩ := chainR_burnin (hD := hD) (hrun := hrun) (hB' := hB')
        (hts := hwI) (hcar := hcarW w ⟨hw.1, le_rfl⟩)
      (hm := hk1) (hmk := le_rfl)
    exact
      { hyps := hD, run := hrun, baseRun := hB', ts_mem := hwI, hm := le_rfl, carried := hcarW,
        cwtOld := fun m h1 hm u hu ↦ hcwtOld m h1 hm u ⟨hu.1, hu.2.trans hwI.2⟩, lamAdm := hlam,
        eraLen := by linarith [hw.2, hts.2], elapsed := helS w hw, half := hhalf,
        halfExc := hhalfExc, enFloor := henf,
        thrEn := fun j h1 hj ↦ hthrEn T' j h1 hj (hNst j h1 hj), thrCd :=
          fun j h1 hj ↦ hthrCd T' j h1 hj (hNst j h1 hj),
        logN4 := hlogN4,
        burnin := fun _ ↦ hburn, ramp_in_era := fun _ ↦ hrampE, core := hcore,
        lower := ⟨fun j h1 hj ↦ ⟨(hP.1 j h1 hj.le).1, (hP.1 j h1 hj.le).2, hP.2.1 j h1 hj.le⟩,
            fun j hj ↦ hP.2.2.1 j hj.le,
          fun j h1 hj ↦ ⟨hP.2.2.2.2.1 j h1 hj.le (Or.inl hj),
            hP.2.2.2.2.2.1 j h1 (by omega) (Or.inl hj.le)⟩, fun _ ↦
            ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1⟩⟩ }
  have hexcL1 : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Ico (T.pl.t k) w,
      StageCarried Cn T T' k s) (hcondw : Tower.StageCond T.pl T'.pl k w), _ :=
    fun w hw hcarW hcondw ↦
    lever_tilt_crude_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
      t₁ w hD hrun hreg
      ⟨hw.1, hw.2.trans hts.2⟩ hcarW hcondw (fun hms ↦ haman (hms.trans hw.2))
  set AM : ℝ := T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) with hAM_def
  have residuesM : ∀ w (_ : w ∈ Icc (T.pl.t k) ts) (_ : T.pl.t k < w) (_ : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s),
      ‖(T'.nbg (k + 1) w).D w - (T'.nbg k w).D w - fderiv ℝ (T'.pl.uL k w) 0‖ ≤ AM ∧
      ‖(T'.nbg k w).D w - T'.pl.Dlt k w‖ ≤ AM ∧
      (|Tower.tr2 ((T'.nbg k w).D w)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
        |Tower.tr2 ((T'.nbg (k + 1) w).D w)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
      AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1) := by
    intro w hw htkw hcarW
    have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
    have hP := pre w hw hcarW
    have PR := preRows w hw hcarW
    have GR := hgrowOf w hwI htkw hcarW PR (gposOf w hw) (gcapOf w hw)
    obtain ⟨δE, -, hδE, hNle, hEsep, hEk, htr⟩ := pdeR_rowE (h := mkCtx w hw hcarW) (htk := htkw)
        (hgrowAt := GR) (hk := hk1) (hreg := hreg)
      (hkout := ⟨(hP.1 k hk1 le_rfl).1, hP.2.1 k hk1 le_rfl⟩)
      (hsteer := fun v hv ↦ hsteer v ⟨hv.1, hv.2.trans hwI.2⟩)
      (hhessE := fun m' hm' v hv x hx ↦ by
        rcases hm' with h | h
        · rw [h] at hx ⊢; exact (hhess_of w hwI hcarW (preRows w hw hcarW) k hk1 le_rfl v
              ⟨(htin k (by omega)).trans hv.1, hv.2⟩ x hx).2
        · rw [h] at hx ⊢; exact hhess1_of w hwI hcarW (preRows w hw hcarW) htkw v hv x hx)
      (hdist1 := fun v hv ↦ (hcarW w ⟨hw.1, le_rfl⟩).2.2.1 v
              ⟨(htin (k + 1) le_rfl).trans hv.1, hv.2⟩)
      (μB := μB) (hmu := hmu_of w hwI hcarW PR htkw GR
        (fun u hu ↦ (preRows w hw hcarW u hu).2.1) (fun u hu ↦ (hcarW u hu).2.2.2.2.1)
        w ⟨htkw, le_rfl⟩) (hthrE := hthrE hk1)
    have hww : w ∈ Icc (T.pl.t k) w := ⟨hw.1, le_rfl⟩
    have hA2nn : 0 ≤ T'.gaugeL Cn (k + 1) *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) := by
      have := (hgposG Cn (k + 1) (by omega) le_rfl).le
      have := Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1))
          (-2 + 2 * (T'.pl.P (k + 1)).β)
      positivity
    refine ⟨?_, ?_, ⟨(htr w hww).1.trans hδE, (htr w hww).2.trans hδE⟩, ?_⟩
    · exact (hEsep w hww).trans (le_of_eq (by rw [hAM_def]))
    · exact (hEk w hww).trans (by rw [hAM_def]; linarith)
    · rw [hAM_def]; exact hNle.trans hδE
  have residues : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (htkw : T.pl.t k < w)
      (hcarW : ∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s), _ := fun w hw htkw hcarW ↦
    have h := residuesM w hw htkw hcarW
    And.intro (h.1.trans h.2.2.2) (And.intro (h.2.1.trans h.2.2.2) h.2.2.1)
  have resAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s) u (hu : u ∈ Ioo (T.pl.t k) w), _ := fun w hw hcarW u hu ↦
    residues u ⟨hu.1.le, hu.2.le.trans hw.2⟩ hu.1 fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu.2.le⟩
  have hδ : (0 : ℝ) ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧ 1e-8 * T.pl.sigmaFlat (k - 1) ≤
      1e-8 * T.pl.sigmaFlat (k - 1) := ⟨by have := hσk1 hk1; positivity, le_rfl⟩
  have hΩcont : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) t₁) :=
    stage_strain_boundR_aux_cont K hK χ₀ hχ η b T k βnext Λnext aPrevNext c T' t₁ hrun
      ht0 htin k le_rfl
  have omegaWin : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Ico (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondw : Tower.StageCond T.pl T'.pl k w),
      ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 := by
    intro w hw hcarW _ u hu
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]; exact hΩpark
    have hum := le_min_iff.1 hu.2
    have hIco : ∀ v ∈ Ico (T.pl.t k) u, T'.pl.Omega k v = 0 := by
      intro v hv
      obtain ⟨u', h1', h2'⟩ : ∃ u', v < u' ∧ u' < u :=
        ⟨(v + u) / 2, by linarith [hv.2], by linarith [hv.2]⟩
      have hu'w : u' < w := h2'.trans_le hum.1
      have hu'I : u' ∈ Icc (T.pl.t k) ts := ⟨hv.1.trans h1'.le, hu'w.le.trans hw.2⟩
      have hcU : ∀ s ∈ Icc (T.pl.t k) u', StageCarried Cn T T' k s :=
        fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans_lt hu'w⟩
      have h := lever_shear_zero_window_ring (h := mkCtx u' hu'I hcU) (hk := hk1)
          (hkout := ((pre u' hu'I hcU).1 k hk1 le_rfl).1)
        (hexc := fun t' ht' h ↦ ((hexcL1 u' hu'I (fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu'w⟩)
          (hcU u' ⟨hu'I.1, le_rfl⟩).1.1) t' ht').1 h) (hΩ0 := hΩpark)
      exact h v ⟨hv.1, lt_min h1' (h1'.trans (h2'.trans_le hum.2))⟩
    have huI : u ∈ Icc (T.pl.t k) t₁ := ⟨hu.1, (hum.1.trans hw.2).trans hts.2⟩
    have hc : ContinuousWithinAt (T'.pl.Omega k) (Icc (T.pl.t k) u) u :=
      (hΩcont u huI).mono (Icc_subset_Icc le_rfl huI.2)
    have h1 := Tower.chain_closed_aux_le_of_Ico (f := T'.pl.Omega k) (c := 0) h0 hc
      fun v hv ↦ (hIco v hv).le
    have h2 := Tower.chain_closed_aux_le_of_Ico (f := fun v ↦ -T'.pl.Omega k v) (c := 0) h0 hc.neg
      fun v hv ↦ by simp [hIco v hv]
    exact le_antisymm h1 (neg_nonpos.1 h2)
  have drives : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Ico (T.pl.t k) w,
      StageCarried Cn T T' k s) (hcondw : Tower.StageCond T.pl T'.pl k w), _ :=
    fun w hw hcarW hcondw ↦
      have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
      have hcarB : ∀ u ∈ Ico (T.pl.t k) w, ∀ s ∈ Icc (T.pl.t k) u, StageCarried Cn T T' k s :=
        fun u hu s hs ↦ hcarW s ⟨hs.1, hs.2.trans_lt hu.2⟩
      have hτk0 : ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 :=
        fun u hu ↦ (hexcL1 w hw hcarW hcondw u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).1
          (hu.2.trans (min_le_right _ _))
      have shear0 : ∀ u ∈ Ico (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0 :=
        fun u hu ↦ omegaWin w hw hcarW hcondw u ⟨hu.1, hu.2.le⟩
      have hres : ∀ u ∈ Ioo (T.pl.t k) w, _ :=
        fun u hu ↦ residues u ⟨hu.1.le, hu.2.le.trans hw.2⟩ hu.1 (hcarB u ⟨hu.1.le, hu.2⟩)
      have hwin := chainR_drive_window (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hreg := hreg) (ts := w) (hts := hwI) (hcar := hcarW) (hcond := hcondw)
        (hjets := fun u hu ↦ (pre u ⟨hu.1, hu.2.le.trans hw.2⟩ (hcarB u hu)).2.2.1)
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (hδE := hδ) (hEsep := fun u hu ↦ (hres u hu).1)
        (hEk := fun u hu ↦ (hres u hu).2.1) (hτk0 := hτk0) (hΩk0 := shear0)
        (htr := fun u hu ↦ (hres u hu).2.2)
      And.intro hwin.1 (And.intro hwin.2.1 (And.intro hwin.2.2
        (chainR_drive_exit (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
          (hreg := hreg) (ts := w) (hts := hwI) (hcar := hcarW) (hcond := hcondw) (hτk0 := hτk0)
          (hΩk0 := shear0) (hyband := hwin.2.2))))
  have jetsAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ∀ u ∈ Icc (T.pl.t k) w, StageJets Cε T' k u := fun w hw hcarW u hu ↦
    (pre u ⟨hu.1, hu.2.trans hw.2⟩ fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu.2⟩).2.2.1
  have tauAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 :=
    fun w hw hcarW hcondW u hu ↦ (hexcL1 w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩)
      (hcondW w ⟨hw.1, le_rfl⟩) u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩).1
        (hu.2.trans (min_le_right _ _))
  have omegaAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), _ :=
    fun w hw hcarW hcondW ↦
      omegaWin w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩)
  have drivesAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), _ :=
    fun w hw hcarW hcondW ↦
      drives w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩)
  have kapAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s) (htkw : T.pl.t k < w), _ := fun w hw hcarW htkw ↦
    kappaC_close_at (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
      (hreg := hreg) (w := w) (hw := ⟨hw.1, hw.2.trans hts.2⟩) (hcar := hcarW)
      (hpre := preRows w hw hcarW)
      (hmuS := hmuS_of w ⟨hw.1, hw.2.trans hts.2⟩ htkw hcarW (preRows w hw hcarW)) (hthrκ := hthrκ)
  have GRAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ∀ s ∈ Ioc (T.pl.t k) w, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s :=
    fun w hw hcarW s hs ↦ hgrowOf s ⟨hs.1.le, hs.2.trans (hw.2.trans hts.2)⟩ hs.1
      (fun u hu ↦ hcarW u ⟨hu.1, hu.2.trans hs.2⟩)
      (fun u hu ↦ preRows w hw hcarW u ⟨hu.1, hu.2.trans hs.2⟩)
      (gposOf s ⟨hs.1.le, hs.2.trans hw.2⟩) (gcapOf s ⟨hs.1.le, hs.2.trans hw.2⟩)
  have hX1 : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hZ1 : T'.pl.manStart (k + 1) ≤ t₁ → T'.pl.childZ k (T'.pl.manStart (k + 1)) = 1 :=
    fun h ↦ by
      unfold Tower.TowerData.childZ
      rw [hrun.2.2.2.2.2.2.2.2.2.2.1 h, hX1, one_mul]
      exact div_self hψ0pos.ne'
  have hkinAt : ∀ w ∈ Icc (T.pl.t k) ts,
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
        T'.IsKinOnRing (k + 1) w R := by
    intro w hw
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrealW, -, -⟩ := id (hrunAt w hw)
    obtain ⟨R, hK, -⟩ := hrealW (k + 1) (by omega) le_rfl
    exact ⟨R, hK⟩
  have hAfk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAloAt : ∀ w, (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) → T.pl.t k ≤ w →
      T'.pl.manStart (k + 1) ≤ w →
      Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k ≤ T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
    intro w hcondW hw hms
    have h := (Tower.stepFacts_suppliers_aux_sc_window (hcondW w ⟨hw, le_rfl⟩)
      (T'.pl.manStart (k + 1)) ⟨hkms.le, hms⟩).1
    rw [(hsc1 k le_rfl).2.2.2.2.1] at h
    exact (le_div_iff₀ hAfk).1 h
  have sweepAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), _ :=
    fun w hw hcarW hcondW ↦
      have hSle : min w (T'.pl.manStart (k + 1)) ≤ w := min_le_left _ _
      childR_sweep_band (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hreg := hreg)
        (S := min w (T'.pl.manStart (k + 1)))
        (hS := ⟨le_min hw.1 hkms.le, hSle.trans (hw.2.trans hts.2)⟩) (hSm := min_le_right _ _)
        (hcar := fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hSle⟩)
        (hjets := fun u hu ↦ jetsAt w hw hcarW u ⟨hu.1, hu.2.trans hSle⟩)
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (hδE := hδ)
        (hEsep := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).1)
        (hEk := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.1)
        (htr := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.2)
        (hτk0 := tauAt w hw hcarW hcondW) (hΩk0 := omegaAt w hw hcarW hcondW) (hσ := hσk1)
  have winF : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), _ :=
    fun w hw hcarW hcondW ↦
      have hSle : min w (T'.pl.manStart (k + 1)) ≤ w := min_le_left _ _
      windowR_exports (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hreg := hreg)
        (S := min w (T'.pl.manStart (k + 1)))
        (hS := ⟨le_min hw.1 hkms.le, hSle.trans (hw.2.trans hts.2)⟩) (hSm := min_le_right _ _)
        (hcar := fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hSle⟩)
        (hjets := fun u hu ↦ jetsAt w hw hcarW u ⟨hu.1, hu.2.trans hSle⟩)
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (hδE := hδ)
        (hEsep := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).1)
        (hEk := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.1)
        (htr := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.2)
        (hτk0 := tauAt w hw hcarW hcondW) (hΩk0 := omegaAt w hw hcarW hcondW) (hσ := hσk1)
  have coefAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) (htkw : T.pl.t k < w)
      (S : ℝ) (hSle : S ≤ w) (hmin : min w (T'.pl.manStart (k + 1)) = S)
      (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w))
      (hKin : T'.IsKinOnRing (k + 1) w R), _ :=
    fun w hw hcarW hcondW htkw S hSle hmin R hKin ↦
      have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
      have hkS : T.pl.t k ≤ S := hmin ▸ le_min hw.1 hkms.le
      have hSms : S ≤ T'.pl.manStart (k + 1) := hmin ▸ min_le_right _ _
      have hcarS : ∀ s ∈ Icc (T.pl.t k) S, StageCarried Cn T T' k s :=
        fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hSle⟩
      have GR := hgrowOf w hwI htkw hcarW (preRows w hw hcarW) (gposOf w hw) (gcapOf w hw)
      childR_coeff_band (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
        (hreg := hreg) (S := S) (hS := ⟨hkS, hSle.trans hwI.2⟩) (hSm := hSms) (hcar := hcarS)
        (hjets := fun u hu ↦ jetsAt w hw hcarW u ⟨hu.1, hu.2.trans hSle⟩)
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (hδE := hδ)
        (hEsep := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).1)
        (hEk := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.1)
        (htr := fun u hu ↦ (resAt w hw hcarW u ⟨hu.1, hu.2.trans_le hSle⟩).2.2)
        (hτk0 := fun u hu ↦ tauAt w hw hcarW hcondW u (hmin ▸ hu))
        (hΩk0 := fun u hu ↦ omegaAt w hw hcarW hcondW u (hmin ▸ hu)) (hσ := hσk1)
        (hPDEk := ((pre S ⟨hkS, hSle.trans hw.2⟩ hcarS).1 k hk1 le_rfl).1)
        (τ' := w) (hτ := ⟨hSle, hwI.2⟩) (R := R) (hKin := hKin)
        (hκC := fun t ht ↦ (kapAt w hw hcarW htkw t ⟨ht.1, ht.2.trans hSle⟩).2)
        (hhessΓ := fun u hu ↦
          hhessC_of w hwI hcarW (preRows w hw hcarW) htkw GR u ⟨hu.1, hu.2.trans hSle⟩)
        (hHbud := childR_coeff_band_aux_Hbud (hD := hD) (T' := T')
          (hlogN := hlogN4 k hk1 (by omega)) (hψ1 := hψ100.trans (by norm_num))
          (hthrM' := hthrM'))
        (μB := μB)
        (hmu := fun u hu ↦ ((hmu_of w hwI hcarW (preRows w hw hcarW) htkw GR
          (fun u hu ↦ (preRows w hw hcarW u hu).2.1) (fun u hu ↦ (hcarW u hu).2.2.2.2.1))
          w ⟨htkw, le_rfl⟩ u ⟨hu.1, hu.2.trans hSle⟩).2)
        (hμB := childR_coeff_band_aux_muB Cn T T' k hk1 (hlogN4 k hk1 (by omega))
          (hlogN4 (k + 1) (by omega) le_rfl) (hσk1 hk1) μB hthrE)
  have gainAtW : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s)
      (hms : T'.pl.manStart (k + 1) ≤ w), _ := fun w hw hcarW hcondW hms ↦
    have htkw : T.pl.t k < w := hkms.trans_le hms
    have hsw := min_eq_right hms ▸ sweepAt w hw hcarW hcondW
    (hkinAt w hw).elim fun R hKin ↦
      have hcoef := coefAt w hw hcarW hcondW htkw _ hms (min_eq_right hms) R hKin
      childR_window_gain_box T T' k hκ (hSR.S7_rho k hk1 le_rfl)
        (hSR.Aflat_pos (k - 1) (by omega)) hsw.2.2.2.2.2.1 hcoef.1 hkms
        ((T'.nbg (k + 1) w).sigma κc) R.ac R.bc
        (childR_window_kinematics T T' k hrun.1 w htkw R hKin (hμall w hw)
          (T'.pl.manStart (k + 1)) hms)
        hsw.1 (hsw.2.1.imp fun _ h ↦ ⟨h.1, h.2.1⟩) hsw.2.2.1 (hZ1 (hms.trans (hw.2.trans hts.2)))
        hcoef.2
  have boxAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s)
      (hms : T'.pl.manStart (k + 1) ≤ w), _ := fun w hw hcarW hcondW hms ↦
    have hG := gainAtW w hw hcarW hcondW hms
    have hWF := winF w hw hcarW hcondW (T'.pl.manStart (k + 1))
      (by rw [min_eq_right hms]; exact ⟨hkms.le, le_rfl⟩)
    childR_window_box (T' := T') (hgb := ⟨hG.1.2.1, hG.2.1, hG.2.2⟩) (hκ := hκ) (hAk := hAfk)
      (hAlo := hAloAt w hcondW hw.1 hms) (hexitA := (drivesAt w hw hcarW hcondW).2.2.2 hms)
      (hAf4 := (theoremHR_chain_at_aux_af4 (hD := hD) (c := c) (T' := T') (t₁ := w)
        (hrun := hrunAt w hw) (hB' := hB') (hcar := hcarW w ⟨hw.1, le_rfl⟩)).2.1)
      (hkhatms := hWF.2.2.2.2.2.2.2.1) (hkhatms' := hWF.2.2.2.2.2.2.2.2) (hψ := hψ100)
  have driveAt : ∀ w (_ : w ∈ Icc (T.pl.t k) ts) (_ : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (_ : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s),
      Tower.StageDrive T.pl T'.pl k w ∧
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) := by
    intro w hw hcarW hcondW
    have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
    have hresM := fun u (hu : u ∈ Ioc (T.pl.t k) w) ↦ residuesM u ⟨hu.1.le, hu.2.trans hw.2⟩ hu.1
      fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu.2⟩
    have hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁ := fun hms ↦ by
      have htkw : T.pl.t k < w := hkms.trans_le hms
      have PR := preRows w hw hcarW
      have GR := GRAt w hw hcarW
      exact chainR_drive_manoeuvre (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
          (hB' := hB') (hreg := hreg)
        (ts := w) (hts := hwI) (htk := htkw)
        (helapsed := helS w hw) (hov := fun sv hx ↦ hovS w hw.2 sv hx)
        (hrec := fun s hs ↦ ⟨hcondW s hs, (PR s hs).1, (PR s hs).2.2.1⟩)
        (hcar := hcarW) (hgrow := GR) (hms := hms)
        (haman := fun hms' ↦ haman (hms'.trans hw.2))
        (hexc := hexcL1 w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩))
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (δM := AM)
        (hδM := ⟨le_of_eq hAM_def.symm, (residuesM w hw htkw hcarW).2.2.2,
          hAM_def ▸ hthrM (hms.trans hw.2), hAM_def ▸ hthrM'⟩)
        (hEsep := fun u hu ↦ (hresM u hu).1) (hEk := fun u hu ↦ (hresM u hu).2.1)
        (hhessΓ := fun m' hm' u hu x hx ↦ by
          rcases hm' with h | h
          · rw [h] at hx ⊢; exact (hhess_of w hwI hcarW (preRows w hw hcarW) k hk1 le_rfl u
                ⟨(htin k (by omega)).trans hu.1.le, hu.2⟩ x hx).1
          · rw [h] at hx ⊢; exact hhessC_of w hwI hcarW (preRows w hw hcarW) (hkms.trans_le hms)
                (GR w ⟨hkms.trans_le hms, le_rfl⟩) u ⟨hu.1.le, hu.2⟩ x hx)
        (hκC := kapAt w hw hcarW htkw)
        (hcross := fun s hs ↦ by
          have hsI : s ∈ Icc (T.pl.t k) ts := ⟨hs.1.le, hs.2.trans hw.2⟩
          have hcarS : ∀ u ∈ Icc (T.pl.t k) s, StageCarried Cn T T' k u :=
            fun u hu ↦ hcarW u ⟨hu.1, hu.2.trans hs.2⟩
          have hPs := pre s hsI hcarS
          exact pdeR_leverCross (h := mkCtx s hsI hcarS) (hk := hk1)
            (hkout := ⟨(hPs.1 k hk1 le_rfl).1, hPs.2.1 k hk1 le_rfl⟩)
            (hthrNcr := hthrNcr) (hthrNcrAbs := ⟨hthrNcrAbs.1, hslackCn⟩))
        (hthrConj := hthrConj)
        (hwinF := fun s hs ↦ (winF w hw hcarW hcondW) s hs)
        (hbox := fun hms' ↦ have B := boxAt w hw hcarW hcondW hms'
          ⟨B.1, B.2.1, B.2.2.1, B.2.2.2.1, B.2.2.2.2.1, B.2.2.2.2.2.1⟩)
    have hwinlow : T'.pl.manStart (k + 1) ≤ w → T.pl.t k + 0.7 / T'.pl.sigmaFlat (k - 1) ≤
        T'.pl.manStart (k + 1) := fun hms ↦ by
      have hsw := sweepAt w hw hcarW hcondW
      have hS : min w (T'.pl.manStart (k + 1)) = T'.pl.manStart (k + 1) := min_eq_right hms
      rw [hsw.2.2.2.2.2.1.2.2.2]
      exact hsw.2.2.2.2.1 hS
    have hsteerHalf : ∀ u ∈ Icc (T.pl.t k) w, |deriv T'.pl.ψ u| ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hw.1 with heq | htkw
      · intro u hu
        have hu0 : u = T.pl.t k := le_antisymm (heq ▸ hu.2) hu.1
        rw [hu0]
        have hSt' := stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k
            hrun.1 hD.state
        have htkpos : 0 < T.pl.t k := by
          have h := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by change 0 ≤ k; omega) (show k ∈
              {i | i ≤ k} by change k ≤ k; exact le_rfl)
            (by omega : 0 < k)
          rwa [hSR.t_zero] at h
        have h := hSt'.1.S9_half
        rw [htk'] at h
        rwa [hdiffk.derivWithin (uniqueDiffOn_Icc htkpos _ ⟨htkpos.le, le_rfl⟩)] at h
      · exact theoremHR_chain_at_aux_rateHalf (hD := hD) (c := c) (T' := T') (t₁ := t₁)
            (hrun := hrun) (w := w) (hw := hwI)
          (htkw := htkw) (hrec := fun s hs ↦
            ⟨hcondW s hs, (preRows w hw hcarW s hs).1, (preRows w hw hcarW s hs).2.2.1⟩)
          (haman := fun hms ↦ haman (hms.trans hw.2)) (hdm := hdm)
            (hNst := hNst (k + 1) (by omega) le_rfl)
          (hEk := fun u hu ↦ (hresM u ⟨hu.1, hu.2.le⟩).2.1)
    exact ⟨chainR_drive (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun) (ts := w)
      (hts := hwI) (hcar := hcarW) (hdm := hdm) (hwinF := winF w hw hcarW hcondW)
      (hwinlow := hwinlow) (hsteerHalf := hsteerHalf), hdm⟩
  have xiAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      ∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
      T'.IsKinOnRing (k + 1) w R →
      ContinuousOn (T'.pl.xiN (k + 1)) (Icc (T'.pl.tIn (k + 1)) w) ∧
        ∀ t ∈ Icc (T'.pl.tIn (k + 1)) w, T'.pl.xiN (k + 1) t ≠ 0 := by
    intro w hw hcarW hcondW R hKin
    refine ⟨?_, fun t ht hzero ↦ ?_⟩
    · have hXc : ContinuousOn R.Xt (Icc (T'.pl.tIn (k + 1)) w) :=
        fun s hs ↦ (R.phase.solves s hs).continuousWithinAt
      exact ((Evolution.reg_uFrPres_pkg_aux_linVec_cont (T'.pl.P (k + 1)).M).comp_continuousOn
        hXc).congr fun s hs ↦ by rw [hKin.xiN_eq s hs]; rfl
    · rw [show T'.pl.tIn (k + 1) = T.pl.t k from htk'] at ht
      have hlev := (driveAt t ⟨ht.1, ht.2.trans hw.2⟩ (fun s hs ↦ hcarW s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ hcondW s ⟨hs.1, hs.2.trans ht.2⟩)).1.2.2.2.1
      have hp0 : perp (0 : R2) = 0 := by ext i; fin_cases i <;> simp [perp]
      rw [hzero, hp0, inner_zero_left] at hlev
      exact lt_irrefl _ hlev
  have rowsAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) (htkw : T.pl.t k < w)
      (S : ℝ) (hSle : S ≤ w) (hmin : min w (T'.pl.manStart (k + 1)) = S)
      (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w))
      (hKin : T'.IsKinOnRing (k + 1) w R), _ :=
    fun w hw hcarW hcondW htkw S hSle hmin R hKin ↦
      have hnbg := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext w
        (hrunAt w hw) (hreg.mono (hw.2.trans hts.2)) (k + 1) (by omega) le_rfl
        (lt_of_le_of_lt (htin (k + 1) le_rfl) htkw)
      have hxi := xiAt w hw hcarW hcondW R hKin
      And.intro (childR_window_kinematics T T' k hrun.1 w htkw R hKin (hμall w hw) S hSle)
        (And.intro (coefAt w hw hcarW hcondW htkw S hSle hmin R hKin).2
          (childR_window_rows_aux_cont T' hκ (k + 1) w R hKin hxi.1 hxi.2 hnbg.2.2.1 hnbg.2.2.2
            hnbg.2.1))
  have winAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s),
      StageWindowRing T k T' w ∧
      (T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
        1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
          1.44 * T'.pl.growth (k + 1) u) := by
    intro w hw hcarW hcondW
    by_cases hms : T'.pl.manStart (k + 1) ≤ w
    swap
    · exact ⟨fun h ↦ absurd h hms, fun h ↦ absurd h hms⟩
    have htkw : T.pl.t k < w := hkms.trans_le hms
    obtain ⟨hAf4T, -, hσA⟩ := theoremHR_chain_at_aux_af4 (hD := hD) (c := c) (T' := T') (t₁ := w)
      (hrun := hrunAt w hw) (hB' := hB') (hcar := hcarW w ⟨hw.1, le_rfl⟩)
    obtain ⟨R₀, hKin₀⟩ := hkinAt w hw
    have hsw := sweepAt w hw hcarW hcondW
    rw [min_eq_right hms] at hsw
    obtain ⟨hZc, ⟨ζ, hζd, hζband, -⟩, hZ0, -, hwin07, hlayW, -⟩ := hsw
    obtain ⟨c2, c3, c4, c5, c6⟩ :=
      childR_window_rows T T' k hκ (hSR.S7_rho k hk1 le_rfl) (hSR.Aflat_pos (k - 1) (by omega))
        hAfk hlayW (by rw [hlayW.2.1]; exact Real.sqrt_pos.2 (mul_pos hκ hAfk)) hkms htk' hψ0pos
        hψ100 w hms hσA hAf4T (hAloAt w hcondW hw.1 hms) ((drivesAt w hw hcarW hcondW).2.2.2 hms)
        (hwin07 rfl) hZc ⟨ζ, hζd, hζband⟩ hZ0 (hZ1 (hms.trans (hw.2.trans hts.2))) R₀ hKin₀
        (rowsAt w hw hcarW hcondW htkw _ hms (min_eq_right hms))
    exact ⟨fun _ ↦ ⟨(boxAt w hw hcarW hcondW hms).2.2.2.2.2.2, c2, c3, c4, c5⟩, fun _ ↦ c6⟩
  have winPreAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) (htkw : T.pl.t k < w)
      (hlt : w < T'.pl.manStart (k + 1)), _ := fun w hw hcarW hcondW htkw hlt ↦
    have hmin : min w (T'.pl.manStart (k + 1)) = w := min_eq_left hlt.le
    have hsw := hmin ▸ sweepAt w hw hcarW hcondW
    have haf := theoremHR_chain_at_aux_af4 (hD := hD) (c := c) (T' := T') (t₁ := w)
      (hrun := hrunAt w hw) (hB' := hB') (hcar := hcarW w ⟨hw.1, le_rfl⟩)
    have hZle : ∀ t ∈ Icc (T.pl.t k) w, T'.pl.childZ k t ≤ 1 := fun t ht ↦ by
      have h := hrun.2.2.2.2.2.2.2.2.2.1 hk1 t ⟨ht.1, ht.2.trans (hw.2.trans hts.2)⟩
        (lt_of_le_of_lt ht.2 hlt)
      rw [hX1, one_mul] at h
      unfold Tower.TowerData.childZ
      exact (div_le_one hψ0pos).2 h.le
    (hkinAt w hw).elim fun R₀ hKin₀ ↦ childR_window_rows_pre T T' k hκ (hSR.S7_rho k hk1 le_rfl)
      (hSR.Aflat_pos (k - 1) (by omega)) hAfk hsw.2.2.2.2.2.1
      (by rw [hsw.2.2.2.2.2.1.2.1]; exact Real.sqrt_pos.2 (mul_pos hκ hAfk)) htk' hψ0pos hψ100 w w
      htkw le_rfl haf.2.2 haf.1 hsw.1 (hsw.2.1.imp fun _ h ↦ ⟨h.1, h.2.1⟩) hsw.2.2.1 hZle R₀
      hKin₀ (rowsAt w hw hcarW hcondW htkw w le_rfl hmin)
  have winRowsAt : ∀ w (_ : w ∈ Icc (T.pl.t k) ts) (_ : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (_ : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), StageWindowRing T k T' w :=
    fun w hw hcarW hcondW ↦ (winAt w hw hcarW hcondW).1
  have winG4At : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s), _ :=
    fun w hw hcarW hcondW ↦ (winAt w hw hcarW hcondW).2
  have leverAt : ∀ w (hw : w ∈ Icc (T.pl.t k) ts) (hcarW : ∀ s ∈ Icc (T.pl.t k) w,
      StageCarried Cn T T' k s)
      (hcondW : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s)
      (hms : T'.pl.manStart (k + 1) ≤ w), _ := fun w hw hcarW hcondW hms ↦
    have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
    have htkw : T.pl.t k < w := hkms.trans_le hms
    have PR := preRows w hw hcarW
    have GR := GRAt w hw hcarW
    (manR_laws (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hB' := hB') (hreg := hreg)
        (ts := w) (hts := hwI) (htk := htkw)
        (hrec := fun s hs ↦ ⟨hcondW s hs, (PR s hs).1, (PR s hs).2.2.1⟩)
        (hcar := hcarW) (hgrow := GR) (hms := hms)
        (hexc := hexcL1 w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩))
        (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (δM := AM)
        (hδM := ⟨le_of_eq hAM_def.symm, (residuesM w hw htkw hcarW).2.2.2,
          hAM_def ▸ hthrM (hms.trans hw.2), hAM_def ▸ hthrM'⟩)
        (hhessΓ := fun m' hm' u hu x hx ↦ by
          rcases hm' with h | h
          · rw [h] at hx ⊢; exact (hhess_of w hwI hcarW (preRows w hw hcarW) k hk1 le_rfl u
                ⟨(htin k (by omega)).trans hu.1.le, hu.2⟩ x hx).1
          · rw [h] at hx ⊢; exact hhessC_of w hwI hcarW (preRows w hw hcarW) (hkms.trans_le hms)
                (GR w ⟨hkms.trans_le hms, le_rfl⟩) u ⟨hu.1.le, hu.2⟩ x hx)
        (hκC := kapAt w hw hcarW htkw)
        (hthrConj := hthrConj)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have recordsAt :=
    theoremHR_chain_at_aux_recordsAt
      (hchain := hchain)
      (htime := htime) (c := c) (T' := T') (t₁ := t₁) (ts := ts) (hts := hts) (haman := haman)
      (hpark := hpark) (ρ := ρ)
      (LO := LO) (LI := LI) (μB := μB) (gposOf := gposOf) (gcapOf := gcapOf)
      (hψwin := ⟨hψ0pos, hψ100⟩) (hk1 := hk1)
      (ht0 := ht0) (htin := htin) (hψ1 := hψ1) (hεT0 := hεT0) (hεN0 := hεN0) (hStS := hStS)
      (hSnS := hSnS) (heraS := heraS) (helS := helS)
      (pre := pre) (preRows := preRows) (mkCtx := mkCtx) (drives := drives) (hΩcont := hΩcont)
      (omegaWin := omegaWin) (driveAt := driveAt) (leverAt := leverAt)
  have exitAt : ∀ (_ : ∀ s ∈ Icc (T.pl.t k) ts,
      StageCarried Cn T T' k s) (_ : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s),
      StageExitRing T k T' ts := by
    intro hcarI hcondI
    obtain ⟨_, _, _, hexitT⟩ := drivesAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI
    refine ⟨hψ0pos, hψ800, fun hms ↦ ?_, omegaAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI⟩
    · have hsw := sweepAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI
      rw [min_eq_right hms] at hsw
      obtain ⟨hZc, ⟨ζ, hζd, _, hζpt⟩, _, hZband, -, -, -⟩ := hsw
      have hsweep := window_sweep_boundR (k := k) T' (T.pl.t k) (T'.pl.manStart (k + 1)) hkms.le ζ
          hZc hζd hζpt hZband
      have hbox := boxAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI hms
      have hϖ : 0 < T'.pl.varpiS k := by
        unfold Tower.TowerData.varpiS
        exact mul_pos hψ0pos (Real.sqrt_pos.2 (mul_pos hκ
          ((mul_pos (Real.exp_pos _) hAfk).trans_le (hAloAt ts hcondI hts.1 hms))))
      have hG := gainAtW ts ⟨hts.1, le_rfl⟩ hcarI hcondI hms
      have hfloor : Real.exp (0.634 * T.pl.rho k ^ (1 / 2 : ℝ)) ≤
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) :=
        (Real.exp_le_exp.2 hG.1.1).trans_eq (Real.exp_log hG.1.2.1)
      exact ⟨hϖ, hfloor, hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.2.2.1, hexitT hms, hsweep⟩
  have tail :=
    theoremHR_chain_at_aux_tail
      (hchain := hchain)
      (htime := htime) (c := c) (T' := T') (t₁ := t₁)
      (hH2strict_of := growing_H2strict_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁)
            (hrun := hrun) (hreg := hreg)
        (hlam := hlam) (hpa := hpa) (LO := LO) (hLO := hLO) (hera := hera) (AM := AM)
            (hAM_def := hAM_def))
      (ts := ts) (hts := hts) (helapsed := helapsed) (hov := hov) (haman := haman) (hpark := hpark)
            (ρ := ρ) (LO := LO) (LI := LI) (μB := μB) (hweak := hweak)
      (gposOf := gposOf) (gcapOf := gcapOf) (hψ800 := hψ800) (hG1 := hG1) (hΛ0 := hΛ0)
            (hexcPre := hexcPre) (hμall := hμall) (winG4At := winG4At)
      (winPreT := winPreAt) (hk1 := hk1) (hkms := hkms) (hprop := hprop) (htk' := htk') (ht0 := ht0)
            (htin := htin) (hkinT := hkinT) (hψ0pos := hψ0pos)
      (hgposG := hgposG) (hσk1 := hσk1) (hrunS := hrunAt ts ⟨hts.1, le_rfl⟩)
      (hregS := hreg.mono hts.2) (hψ1 := hψ1) (helS := helS) (hovS := hovS) (pre := pre)
      (preRows := preRows)
      (mkCtx := mkCtx) (hexcL1 := hexcL1) (AM := AM) (hAM_def := hAM_def) (residuesM := residuesM)
            (winF := winF)
      (boxAtW := fun w hw hcarW hcondW hms ↦ have B := boxAt w hw hcarW hcondW hms
        ⟨B.1, B.2.1, B.2.2.1, B.2.2.2.1, B.2.2.2.2.1, B.2.2.2.2.2.1⟩) (driveAt := driveAt)
      (winRowsAt := winRowsAt) (recordsAt := recordsAt) (exitAt := exitAt)
  rcases eq_or_lt_of_le hts.1 with heq | htk
  · subst heq
    obtain ⟨hcondP, hcarP, -, -, -⟩ := hpark
    exact tail (fun s hs ↦ by rw [le_antisymm hs.2 hs.1]; exact hcarP) (fun s hs ↦ by
      rw [le_antisymm hs.2 hs.1]; exact hcondP)
  · have hclosed := chainR_closed K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun hreg
      ts hts hpark.2.1 (fun s hs ↦ (hweak s hs).1)
    have hcondts := hclosed.1
    have hcondI : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; exact hcondts
      · exact (hweak s ⟨hs.1, h⟩).1.1.1
    obtain ⟨hcA, hGW⟩ := theoremHR_chain_at_aux_cont (Tr := T') (kk := k) ht0 htin hsmooth
      (fun m h1 hm ↦ ⟨(hprop m h1 hm).1, (hprop m h1 hm).2.1⟩) hkinT
    obtain ⟨hsteerT, hH1T, hH2T, hampT, hlen1T, hlen2T⟩ :=
      theoremHR_chain_at_aux_limits (T₀ := T)
        (Tr := T') hts htk ht0 (fun m _ hmk ↦ htin m (by omega)) hsmooth hdiffk hdifft₁
        (fun s hs ↦ (hweak s hs).1.1) fun m hm hmk ↦
          ⟨(hprop m hm (by omega)).2.1, (hprop m hm (by omega)).1, hGW m hm (by omega),
            (hcA m (by omega)).2, (hcA m (by omega)).1⟩
    have hsp : ∀ v ∈ Ico (T.pl.t k) ts,
        ‖T'.xcDot v‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 :=
      fun v hv ↦ (hweak v hv).1.2.2.2.2.2.2.2.1 v ⟨by rw [htk']; exact hv.1, le_rfl⟩
    have hspeedT : ∀ u ∈ Icc (T'.pl.t k) ts,
        ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 := by
      intro u hu
      rw [htk'] at hu
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · exact hsp u ⟨hu.1, hlt⟩
      · exact Tower.chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.xcDot v‖) htk
          (((hnk.centre_cont.norm) u ⟨ht0.trans hts.1, hts.2⟩).mono (Icc_subset_Icc ht0 hts.2)) hsp
    have hlen2 : T'.pl.manStart (k + 1) ≤ ts → T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
        Real.exp 0.0064 * T.pl.Aflat k := by
      intro hms
      rcases eq_or_lt_of_le hms with _ | h
      · exact (drives ts ⟨hts.1, le_rfl⟩ (fun s hs ↦ (hweak s hs).1) hcondts).2.2.2 hms
      · exact hlen2T h
    have hcarT : StageCarried Cn T T' k ts :=
      ⟨⟨hcondts, hsteerT, hH1T, hH2T, hampT, hlen1T, hlen2⟩, hclosed.2.1, hclosed.2.2.1,
        hclosed.2.2.2.1, hclosed.2.2.2.2.1, hclosed.2.2.2.2.2.1, hclosed.2.2.2.2.2.2.1, hspeedT,
        hclosed.2.2.2.2.2.2.2.1, hclosed.2.2.2.2.2.2.2.2.1, hclosed.2.2.2.2.2.2.2.2.2⟩
    have hcarI : ∀ u ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k u := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with h | h
      · rw [h]; exact hcarT
      · exact (hweak u ⟨hu.1, h⟩).1
    exact tail hcarI hcondI

end Chain
end Tower
end EulerBlowup.Ring
