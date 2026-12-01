/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The analytic rows of the layers and the child

Every layer of a run satisfies the rows of the partial differential equation: the analytic rows
give its background jet bounds and global hypotheses (`chain_pde_layer_rows`), every built layer
satisfies the stage output for every matching recipe (`chain_pde_layer`), and a partial run has its
partial differential equation and size records (`chain_pde`). From them the child layer of the
stage is built (`theoremH_child`). The well formed base `wf_base` and the hypotheses of section 4
are in `BoussinesqBlowup.StageStep.NextStage.ChildLayer.Hypotheses`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The log frequencies of the built layers increase. -/
private theorem chain_pde_layer_rows_aux_logmono {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T' : TowerData κ Pr) (k : ℕ)
    (hS : T'.State Cg k) : ∀ i j, 1 ≤ i → i ≤ j → j ≤ k → 1 ≤ T'.N i ∧ Real.log (T'.N i) ≤
      Real.log (T'.N j) := by
  have hN1 : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ T'.N i := by
    intro i hi hik
    obtain ⟨R, -, -, K, -, hG, -⟩ := hS.2.kin i hi hik
    have h := hG.N_ge
    have hNi : T'.N i = (T'.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    rw [hNi]; exact (Real.one_le_exp (by norm_num)).trans h
  have hstep : ∀ n, 1 ≤ n → n + 1 ≤ k → Real.log (T'.N n) ≤ Real.log (T'.N (n + 1)) := by
    intro n hn hnk
    have h := (hS.1.S7_gauge n hn hnk).2.2.2
    have h0 : 0 ≤ Real.log (T'.N n) := Real.log_nonneg (hN1 n hn (by omega))
    linarith
  intro i j hi hij hjk
  refine ⟨hN1 i hi (by omega), ?_⟩
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (hstep j (by omega) hjk)

/-- The analytic rows applied to a built layer of a run give its background jet bounds and global
hypotheses. -/
private theorem chain_pde_layer_rows {κ : ℝ} {Pr : Profiles} (Cg Ct Nrow : ℝ → ℝ) (Kexp : ℕ)
    (hBGR : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow)
    (hTR : TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (T' : TowerData κ Pr) (k : ℕ) (hS : T'.State Cg k) (hB : T'.BaseOK)
    (hthr : ∀ i, 1 ≤ i → i ≤ k → Nrow (T'.P i).β ≤ T'.N i ∧
      Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β ≤ T'.N i)
    (hCg : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ Cg (T'.P i).β)
    (hsupp : tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) 1)
    (hbs : 2 ≤ Real.log (T'.N 1) ∧ T'.base.N0 ≤ Real.log (T'.N 1) ∧ T'.base.A0 ≤ Real.log (T'.N 1) ∧
      Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1))
    (ts : ℝ) (hts : T'.t k ≤ ts)
    (hOm0 : ∀ u ∈ Icc (T'.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0))
    (hsteer : ∀ u ∈ Icc (T'.t k) ts, |deriv T'.ψ u| ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (holder : ∀ i, 1 ≤ i → i < m →
      (∃ R : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R ∧ Layer.AmpBound (T'.P i) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P i) K ∧
        GaugeHyp κ (T'.P i) (T'.bg i ts) K (T'.N (i - 1)) (Cg (T'.P i).β) ∧
          Layer.S4GlobalHyp (T'.bg i ts) (T'.P i) K) ∧
      ∀ R : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R →
        ∃ tv : ℝ, Layer.StageOutput Pr (T'.P i) (T'.bg i ts) R (T'.N (i - 1)) tv (T'.t i)
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β)) (CshOf Pr (T'.P i).β (Cg (T'.P i).β)))
    (hreal : ∀ i, 1 ≤ i → i < m → ∀ R : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R →
      ∀ t' ∈ Icc (T'.tIn i) ts, ∀ x,
        T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x ∧
        T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) t' x ∧
        T'.uL i t' x = Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) t' x) :
    (∀ u ∈ Icc (T'.tIn m) ts, ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T'.bg m ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Cg (T'.P m).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg m ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Cg (T'.P m).β) ^ (j + 1))) ∧
    (∀ K : S4Const, K.P = Real.log (T'.N m) ^ Cg (T'.P m).β →
      Layer.S4GlobalHyp (T'.bg m ts) (T'.P m) K) ∧
    (∀ u ∈ Icc (T'.tIn m) ts, ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T'.bg m ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Ct (T'.P m).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg m ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N m) ^ Ct (T'.P m).β) ^ (j + 1))) := by
  have hP := Lit.potential_theory_R2
  have hR := hS.1
  have hk : 1 ≤ k := by omega
  have ht0 : T'.t 0 = 0 := hR.t_zero
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htk0 : 0 < T'.t k := by
    rw [← ht0]; exact hR.t_mono (show (0 : ℕ) ≤ k by omega) (show k ≤ k from le_rfl) (by omega)
  set L := Real.log (T'.N m)
  have hlogmono := chain_pde_layer_rows_aux_logmono Cg T' k hS
  have hL1m : Real.log (T'.N 1) ≤ L := (hlogmono 1 m le_rfl hm hmk).2
  have hL2 : 2 ≤ L := hbs.1.trans hL1m
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hβ0, hβ80, -⟩ := hR.beta_dyadic m m hm le_rfl hmk
  have htIn0 : 0 ≤ T'.tIn m := by rw [← ht0]; exact htmono 0 (m - 1) (by omega) (by omega)
  have htInk : T'.tIn m ≤ T'.t k := htmono (m - 1) k (by omega) le_rfl
  have hA2 : 2 ≤ L ∧ T'.base.N0 ≤ L ∧ T'.base.A0 ≤ L ∧ Real.sqrt (κ * T'.base.A0) ≤ L ∧
      ∀ u ∈ Icc (T'.tIn m) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := by
    refine ⟨hL2, hbs.2.1.trans hL1m, hbs.2.2.1.trans hL1m, hbs.2.2.2.trans hL1m, fun u hu ↦ ?_⟩
    rcases le_total u (T'.t k) with h | h
    · exact hR.abs_Om0_le u ⟨htIn0.trans hu.1, h⟩
    · exact hOm0 u ⟨h, hu.2⟩
  have hA3 : ∀ u ∈ Icc (T'.tIn m) ts, |deriv T'.ψ u| ≤ L := by
    intro u hu
    refine le_trans ?_ hL1
    rcases lt_or_ge u (T'.t k) with h | h
    · by_cases hd : DifferentiableAt ℝ T'.ψ u
      · have hmem : u ∈ Icc 0 (T'.t k) := ⟨htIn0.trans hu.1, h.le⟩
        have := hR.S9_vel u hmem
        rwa [hd.derivWithin (uniqueDiffOn_Icc htk0 u hmem)] at this
      · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact zero_le_one
    · exact hsteer u ⟨h, hu.2⟩
  have hlayer : ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.tIn m) ts,
      (1 ≤ (T'.bg i u).Aflat ∧
        tsupport (T'.θL i u) ⊆ Metric.closedBall (0 : R2) L ∧ tsupport (T'.omL i u) ⊆
          Metric.closedBall (0 : R2) L ∧
        ∀ j ≤ (T'.P m).m0 + 2 + ((T'.P m).M + 1) * (2 * (T'.P m).M + 2),
          Analysis.cnorm j (T'.θL i u) ≤ ENNReal.ofReal
            (CszOf Pr (T'.P i).β (Cg (T'.P i).β) j * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
              (Cg (T'.P i).β) j *
              (T'.P i).thetaPark * T'.N i ^ (j : ℝ)) ∧
          Analysis.cnorm j (T'.omL i u) ≤ ENNReal.ofReal
            (CszOf Pr (T'.P i).β (Cg (T'.P i).β) j * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
              (Cg (T'.P i).β) j *
              (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (j : ℝ))) ∧
      (T'.uL i u = biotSavart (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.θL i u)) ∧
      (Real.exp 1 ≤ T'.N i ∧ Nrow (T'.P i).β ≤ T'.N i ∧
        T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧ T'.N i ^ 2 ≤ T'.N (i + 1) ∧
        0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P m).β) := by
    intro i hi him u hu
    obtain ⟨⟨Ri, hKi, _, Ki, hS4i, hGi, _⟩, houti⟩ := holder i hi him
    obtain ⟨tvi, hout⟩ := houti Ri hKi
    have hNi : T'.N i = (T'.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    have htIni : T'.tIn i ≤ T'.tIn m := htmono (i - 1) (m - 1) (by omega) (by omega)
    have hu' : u ∈ Icc (T'.bg i ts).tIn (T'.bg i ts).τ := ⟨htIni.trans hu.1, hu.2⟩
    have hlink := hreal i hi him Ri hKi u hu'
    have hθ : T'.θL i u = Layer.thetaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).1
    have hω : T'.omL i u = Layer.omegaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).2.1
    have huL : T'.uL i u = Layer.uLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).2.2
    have hAf : ∀ τ, T'.tIn i ≤ τ → (T'.bg i τ).Aflat = T'.Aflat4 i := fun τ hτ ↦ by
      simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
          min_self, min_eq_left hτ]
    have hAfu : (T'.bg i u).Aflat = (T'.bg i ts).Aflat := by grind
    have hnu : (T'.bg i u).nu κ (T'.N i) = (T'.bg i ts).nu κ (T'.N i) := by
      unfold Background.nu; rw [hAfu]
    obtain ⟨hβi0, hβi80, hdy⟩ := hR.beta_dyadic i m hi him.le hmk
    obtain ⟨hthr4, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β (T'.N i) hβi0
        (hCg i hi (by omega))
      (hthr i hi (by omega)).2
    have hspec := Tower.thr4_spec Pr Cg Kexp (T'.P i).β
    have hγℓ : (T'.P i).gammaStar * (T'.P i).ell ≤ L := by
      have h0 := habsE.abs0
      have hγ : (T'.P i).gammaStar ≤ Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i) := by
        unfold Tower.gammaStarGauge Tower.gaugeP
        have h := hGi.gammaStar
        unfold LayerParams.gauge at h
        rw [hNi]
        have hg0 : 0 ≤ Real.log (T'.P i).N ^ Cg (T'.P i).β := le_trans (by
          have := hGi.psi0_pos; unfold LayerParams.gammaStar; positivity) h
        linarith
      have hell : (T'.P i).ell = T'.N i ^ (-(2 * (T'.P i).β)) := by unfold LayerParams.ell; rw [hNi]
      have hℓ0 : 0 ≤ (T'.P i).ell := by
        rw [hell]; exact Real.rpow_nonneg (by rw [hNi]; exact (Real.exp_pos _).le) _
      have h1 : Layer.ell0' (Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i))
          (Tower.gaugeP (Cg (T'.P i).β) (T'.N i)) ≤ 1 :=
        min_le_left _ _
      calc (T'.P i).gammaStar * (T'.P i).ell ≤ Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i) *
            (T'.P i).ell :=
            mul_le_mul_of_nonneg_right hγ hℓ0
        _ ≤ 1 := by rw [hell]; exact h0.trans h1
        _ ≤ L := hL1
    have hps :=
      Classical.choose_spec (Layer.piece_smooth Pr (T'.P i).β (Cg (T'.P i).β)) (T'.P i) rfl
      (by rw [← hNi]; exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hthr4) Ri Ki
        (T'.N (i - 1)) hGi hS4i
    have hXs : ContDiff ℝ ∞ (Ri.X u) := Layer.uLayer_decay_X_aux Ri u
    have hθs : ContDiff ℝ ∞ (Layer.thetaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
      unfold Layer.thetaLayer
      refine ContDiff.sum fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        have hz :
            (fun x ↦ Layer.Pres2.realTh Ri.X (T'.P i).N
              (Layer.piece Pr (T'.P i) Ri (T'.N (i - 1)) 0) u x) =
            fun _ ↦ 0 := by
          funext x; simp [Layer.piece, Layer.pieceFam, Layer.Pres2.realTh,
              Layer.Pres2.zero, Analysis.Pres.zero]
        rw [hz]; exact contDiff_const
      · exact (Layer.corrector_residual_small_realTh_aux Ri (T'.P i).N _ u (fun l q ↦
            (hps j hpos u hu' l q).1)).1
    have hωs : ContDiff ℝ ∞ (Layer.omegaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
      have h1 : ContDiff ℝ ∞ (Layer.omegaPieces Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
        unfold Layer.omegaPieces
        refine ContDiff.sum fun j _ ↦ ?_
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          have hz :
              (fun x ↦ Layer.Pres2.realOm Ri.X (T'.P i).N
                (Layer.piece Pr (T'.P i) Ri (T'.N (i - 1)) 0) u x) =
              fun _ ↦ 0 := by
            funext x; simp [Layer.piece, Layer.pieceFam, Layer.Pres2.realOm,
                Layer.Pres2.zero, Analysis.Pres.zero]
          rw [hz]; exact contDiff_const
        · unfold Layer.Pres2.realOm
          refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
          obtain ⟨-, ⟨hs, -⟩, -⟩ := hps j hpos u hu' l q
          exact hs.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
      unfold Layer.omegaLayer
      exact h1.add (contDiff_const.mul Pr.hχc.smooth)
    refine ⟨⟨?_, ?_, ?_, fun j _ ↦ ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hAfu]; exact hGi.Aflat.1
    · rw [hθ]; exact (hout.supp_th u hu').trans (Metric.closedBall_subset_closedBall hγℓ)
    · rw [hω]
      refine (hout.supp_om u hu').trans (Set.union_subset (Metric.closedBall_subset_closedBall hγℓ)
        (hsupp.trans (Metric.closedBall_subset_closedBall hL1)))
    · rw [hθ, hNi]; exact hout.size_th j u hu'
    · rw [hω, hnu, hNi]; exact hout.size_om j u hu'
    · rw [huL, hω]; rfl
    · rw [hω]; exact hωs
    · rw [hθ]; exact hθs
    · refine ⟨by rw [hNi]; exact hGi.N_ge, (hthr i hi (by omega)).1, ?_, ?_, hβi0, hβi80, hdy⟩
      · obtain ⟨-, hii, -, -⟩ := hR.S7_gauge i hi (by omega)
        refine hii.trans (Real.rpow_le_rpow (by
          have := (hlogmono (i + 1) (i + 1) (by omega) le_rfl (by omega)).1
          have h0 : 0 ≤ Real.log (T'.N (i + 1)) := Real.log_nonneg this
          have := (hR.beta_dyadic (i + 1) (i + 1) (by omega) le_rfl (by omega)).1
          positivity) ?_ (by positivity))
        have hβ1 := (hR.beta_dyadic (i + 1) (i + 1) (by omega) le_rfl (by omega)).1
        exact div_le_div_of_nonneg_right ((hlogmono (i + 1) m (by omega) (by omega) hmk).2)
            (by positivity)
      · obtain ⟨-, -, -, hiv⟩ := hR.S7_gauge i hi (by omega)
        have hNi0 : 0 < T'.N i := by linarith [(hlogmono i i hi le_rfl (by omega)).1]
        have hNi1 : 0 < T'.N (i + 1) := by
          linarith [(hlogmono (i + 1) (i + 1) (by omega) le_rfl (by omega)).1]
        calc T'.N i ^ 2 = Real.exp (2 * Real.log (T'.N i)) := by
              rw [show (2 : ℝ) * Real.log (T'.N i) = Real.log (T'.N i) +
                  Real.log (T'.N i) by ring, Real.exp_add,
                Real.exp_log hNi0, sq]
          _ ≤ Real.exp (Real.log (T'.N (i + 1))) := Real.exp_le_exp.2 hiv
          _ = T'.N (i + 1) := Real.exp_log hNi1
  have a1 := (hthr m hm hmk).1
  have hold := fun i hi him u hu ↦ (hlayer i hi him u hu).1
  have hreal' := fun i hi him u hu ↦ (hlayer i hi him u hu).2.1
  have hsch := fun i hi him ↦ (hlayer i hi him (T'.tIn m) ⟨le_rfl, htInk.trans hts⟩).2.2
  have hbgr := hBGR T' m ts hm hB a1 hβ0 hβ80 htIn0 hA2 hA3 hold hreal' hP hsch
  have htr := hTR T' m ts hm hB a1 hβ0 hβ80 htIn0 hA2 hA3 hold hreal' hP hsch
  exact ⟨hbgr.1, hbgr.2, htr⟩

set_option maxHeartbeats 800000 in
-- 384851 heartbeats: 42 `omega`, 14 `linarith`, 3 `nlinarith`; 278-line proof, 37-line statement
/-- Every built layer of a partial run satisfies the stage output of chapter 07 for every matching
recipe. -/
private theorem chain_pde_layer {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hcond : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s)
    (hsteer : ∀ u ∈ Icc (T.t k) ts, |deriv T'.ψ u| ≤ 1)
    (hlen : ts - T.t k ≤ Real.exp 0.0022 * T'.varsigma k)
    (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (holder : ∀ i, 1 ≤ i → i < m →
      (∃ R : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R ∧ Layer.AmpBound (T'.P i) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P i) K ∧
        GaugeHyp κ (T'.P i) (T'.bg i ts) K (T'.N (i - 1)) (Cg (T'.P i).β) ∧
          Layer.S4GlobalHyp (T'.bg i ts) (T'.P i) K) ∧
      T'.ForceOKAt i ts ∧
      ∀ R : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R →
        ∃ tv : ℝ, Layer.StageOutput Pr (T'.P i) (T'.bg i ts) R (T'.N (i - 1)) tv (T'.t i)
          (CszOf Pr (T'.P i).β (Cg (T'.P i).β)) (CshOf Pr (T'.P i).β (Cg (T'.P i).β)))
    (CR' : ℝ) (hCR'pos : 0 < CR') (hCR'le : CR' ≤ (T'.P m).gauge (Cg (T'.P m).β))
    (hH1 : T'.H1m m CR' ts) (hH2 : T'.H2m m ts)
    (hamp : ∀ u ∈ Icc (T'.tIn m) ts, 0 ≤ T'.growth m u ∧ T'.growth m u * (T'.P m).thetaSeed ≤
      2 * (T'.P m).thetaPark)
    (tv : ℝ) (htv : T'.tIn m < tv ∧ tv < T'.t m)
    (hramp3 : ∀ t ∈ Icc (T'.tIn m) (T'.tIn m + (T'.N (m - 1))⁻¹),
      ‖T'.Rhat m t (T'.tIn m)‖ ≤ Real.exp 3)
    (hsel : MonotoneOn (T'.growth m) (Icc tv (T'.t m)) ∧ (∀ t ∈ Ico tv (T'.t m), 0 < T'.whatD m t) ∧
      T'.whatD m (T'.t m) = 0)
    (hΛ : Real.exp (T'.P m).Λ = T'.growth m (T'.t m)) :
    ((∃ R : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m ts) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m ts) (T'.P m) K) ∧
      T'.ForceOKAt m ts) ∧
    ∀ R : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R →
      ∃ tv' : ℝ, Layer.StageOutput Pr (T'.P m) (T'.bg m ts) R (T'.N (m - 1)) tv' (T'.t m)
        (CszOf Pr (T'.P m).β (Cg (T'.P m).β)) (CshOf Pr (T'.P m).β (Cg (T'.P m).β)) := by
  obtain ⟨hagree, -, -, -, ⟨hψs, -, hψ₁⟩, -, -⟩ :=
    TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext t₁ hrun
  have hκ := hD.kpos
  have hk := hD.hk
  have hS' : T'.State Cg k := state_transport Cg T T' k hagree hD.state
  have hR' := hS'.1
  have hmonoT : StrictMonoOn T.t {i | i ≤ k} := hD.state.1.t_mono
  obtain ⟨hsc, -, -, hbase⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hagree hmonoT
  have htk : T'.t k = T.t k := (hsc k le_rfl).1
  have ht0 : T'.t 0 = 0 := hR'.t_zero
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hR'.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htkts : T'.t k ≤ ts := by rw [htk]; exact hts.1
  have htInk : T'.tIn m ≤ T'.t k := htmono (m - 1) k (by omega) le_rfl
  have htIn_ts : T'.tIn m ≤ ts := htInk.trans htkts
  have htIn_lt : T'.tIn m < ts :=
    lt_of_lt_of_le (hR'.t_mono (show m - 1 ≤ k by omega) (show k ≤ k from le_rfl) (by omega)) htkts
  have hts0 : 0 < ts :=
    lt_of_le_of_lt (by rw [← ht0]; exact htmono 0 (m - 1) (by omega) (by omega)) htIn_lt
  have hNm : T'.N m = (T'.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  obtain ⟨hβ0, hβ80, -⟩ := hR'.beta_dyadic m m hm le_rfl hmk
  have hthr' : ∀ i, 1 ≤ i → i ≤ k →
      Nrow (T'.P i).β ≤ T'.N i ∧ Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β ≤ T'.N i := by
    intro i hi hik
    obtain ⟨-, -, hP, hN, -⟩ := hsc i hik
    rw [hP, hN]
    have hβ := (hD.state.1.beta_dyadic i i hi le_rfl hik).1
    exact ⟨(hD.nrow _ hβ).trans (hD.thr i hi hik), (hD.ndom _ hβ).trans (hD.thr i hi hik)⟩
  have hCg' : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ Cg (T'.P i).β := by
    intro i hi hik
    obtain ⟨hb0, hb80, -⟩ := hR'.beta_dyadic i i hi le_rfl hik
    have h := hD.cg _ hb0 hb80
    have : 0 ≤ 8 / (T'.P i).β := by positivity
    linarith
  have hN1 : T'.N 1 = T.N 1 := (hsc 1 hk).2.2.2.1
  have hsq : Real.sqrt (κ * T'.base.A0) = Real.sqrt 1e5 := by rw [hB'.normalisation]
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨hbsN0, hbsA0, hbsσ⟩ := hD.basesmall
  have hbs' : 2 ≤ Real.log (T'.N 1) ∧ T'.base.N0 ≤ Real.log (T'.N 1) ∧
      T'.base.A0 ≤ Real.log (T'.N 1) ∧
      Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1) := by grind
  have hlogmono := chain_pde_layer_rows_aux_logmono Cg T' k hS'
  have hL1m : Real.log (T'.N 1) ≤ Real.log (T'.N m) := (hlogmono 1 m le_rfl hm hmk).2
  have hL3 : 3 ≤ Real.log (T'.N m) := by linarith
  have hdiff_ts : DifferentiableAt ℝ T'.ψ ts := by
    rcases eq_or_lt_of_le hts.2 with h | h
    · rw [h]; exact hψ₁
    · exact (hψs.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hts0 h)
  have hrun' := Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun
      hmonoT.monotoneOn hts hdiff_ts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hkinR⟩ := hrun'
  obtain ⟨R, hK, -⟩ := hkinR m hm (by omega)
  have hreal : ∀ i, 1 ≤ i → i ≤ k → ∀ R' : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R' →
      ∀ t' ∈ Icc (T'.tIn i) ts, ∀ x,
        T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x ∧
        T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x ∧
        T'.uL i t' x = Layer.uLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x := by
    intro i hi hik R' hK' t' ht' x
    obtain ⟨Ri, hKi, hli⟩ := hkinR i hi (by omega)
    obtain ⟨h1, h2, h3, -, -⟩ :=
      Tower.layer_congr_of_isKinOn T' i ts (T'.N (i - 1)) Ri R' hKi hK' t' ht' x
    obtain ⟨a, b, c'⟩ := hli t' ht' x
    exact ⟨a.trans h1, b.trans h2, c'.trans h3⟩
  have hgr : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      ∀ s ∈ Icc (T'.tIn m) ts, R'.growth s = T'.growth m s ∧ R'.whatD s = T'.whatD m s ∧
        R'.Rhat s (T'.tIn m) = T'.Rhat m s (T'.tIn m) := by
    intro R' hK' s hs
    have h := hK'.Rhat_eq (T'.tIn m) ⟨le_rfl, hs.1.trans hs.2⟩ s hs
    exact ⟨by change R'.Rhat s (T'.tIn m) (e 0) 0 = T'.Rhat m s (T'.tIn m) (e 0) 0; rw [h],
      by change R'.Rhat s (T'.tIn m) (e 0) 1 = T'.Rhat m s (T'.tIn m) (e 0) 1; rw [h], h⟩
  have hampOf : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      Layer.AmpBound (T'.P m) R' := by
    intro R' hK' t ht
    rw [(hgr R' hK' t ht).1]
    exact hamp t ht
  have htm_ts : T'.t m ≤ ts := (htmono m k hmk le_rfl).trans htkts
  have hrampOf : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      ∀ t ∈ Icc (T'.bg m ts).tIn (T'.bg m ts).τ, t ≤ (T'.bg m ts).tIn + (T'.N (m - 1))⁻¹ →
        ‖R'.Rhat t (T'.bg m ts).tIn‖ ≤ Real.exp 3 := by
    intro R' hK' t ht htr
    have ht' : t ∈ Icc (T'.tIn m) ts := ht
    rw [show (T'.bg m ts).tIn = T'.tIn m from rfl, (hgr R' hK' t ht').2.2]
    exact hramp3 t ⟨ht'.1, htr⟩
  have hselOf : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      Layer.HabSel R' tv (T'.t m) := by
    intro R' hK'
    have hsub : Icc tv (T'.t m) ⊆ Icc (T'.tIn m) ts := Icc_subset_Icc htv.1.le htm_ts
    refine ⟨?_, fun t ht ↦ ?_, ?_⟩
    · intro a ha b hb hab
      rw [(hgr R' hK' a (hsub ha)).1, (hgr R' hK' b (hsub hb)).1]
      exact hsel.1 ha hb hab
    · rw [(hgr R' hK' t (hsub (Ico_subset_Icc_self ht))).2.1]; exact hsel.2.1 t ht
    · rw [(hgr R' hK' (T'.t m) (hsub (right_mem_Icc.2 htv.2.le))).2.1]; exact hsel.2.2
  have hΛOf : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      Layer.ReadsOffLambda (T'.P m) R' (T'.t m) := by
    intro R' hK'
    change Real.exp (T'.P m).Λ = R'.growth (T'.t m)
    rw [(hgr R' hK' (T'.t m) ⟨htmono (m - 1) m (by omega) hmk, htm_ts⟩).1]; exact hΛ
  obtain ⟨R₀, -, -, K₀, -, hG₀, -⟩ := hS'.2.kin m hm hmk
  have hAf : ∀ τ, T'.tIn m ≤ τ → (T'.bg m τ).Aflat = T'.Aflat4 m := fun τ hτ ↦ by
    simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
        min_self, min_eq_left hτ]
  have hAeq : (T'.bg m ts).Aflat = (T'.bg m (T'.t k)).Aflat := by rw [hAf ts htIn_ts, hAf _ htInk]
  obtain ⟨Ct, hCt, hTR⟩ := hD.taylor
  have hγ := chain_pde_layer_gammaStar Cg T' k hS' hB' m hm hmk hL3
  obtain ⟨K, hKCR, hKP, hKT, hKCX, hGK⟩ :=
    chain_pde_layer_gauge Cg Ct (T'.P m) hβ0 (T'.bg m (T'.t k)) (T'.bg m ts)
    K₀ (T'.N (m - 1)) hG₀ hAeq (hCt _ hβ0 hβ80) CR' hCR'pos hCR'le (by rw [← hNm]; exact hL3)
      (by rw [← hNm]; exact hγ)
  have hA0eq : T'.Agrad 0 (T'.t 1) = T'.base.A0 :=
    (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T' _).2.2.1
  have hOm0 : ∀ u ∈ Icc (T'.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := by
    intro u hu
    have hu' : u ∈ Icc (T.t k) ts := by rw [← htk]; exact hu
    have hc := hcond u hu'
    have hclk : T'.clock 0 u ∈ Icc (2.12 : ℝ) 2.467 := by
      have h1u : T'.t 1 ≤ u := (htmono 1 k hk le_rfl).trans hu.1
      have htk0 : 0 ≤ T'.t k := by rw [← ht0]; exact htmono 0 k (by omega) le_rfl
      have hu0 : u ∈ Icc (T'.tIn 0) u :=
        ⟨by unfold TowerData.tIn; rw [show (0 : ℕ) - 1 = 0 from rfl, ht0]; linarith [hu.1], le_rfl⟩
      rcases Nat.lt_or_ge k 2 with hk1 | hk2
      · exact (hc.2.1 0 (by omega)).clock u hu0 h1u
      · exact (hc.1 0 (by omega)).clock u hu0 h1u
    have hσ : T'.sigmaS2 0 = Real.sqrt (κ * T'.base.A0) := by
      unfold TowerData.sigmaS2; rw [hA0eq]
    have hσpos : 0 < T'.sigmaS2 0 := by rw [hσ, hsq]; linarith
    have hΩ : T'.Om0 u = T'.clock 0 u * T'.sigmaS2 0 := by
      unfold TowerData.clock; rw [div_mul_cancel₀ _ hσpos.ne']; rfl
    rw [hΩ, abs_mul, abs_of_pos hσpos, hσ]
    have : |T'.clock 0 u| ≤ 2.467 := abs_le.2 ⟨by linarith [hclk.1], hclk.2⟩
    nlinarith [Real.sqrt_nonneg (κ * T'.base.A0)]
  have hsteer' : ∀ u ∈ Icc (T'.t k) ts, |deriv T'.ψ u| ≤ 1 := by rw [htk]; exact hsteer
  obtain ⟨hrowsCg, hglob, hrowsCt⟩ :=
    chain_pde_layer_rows Cg Ct Nrow Kexp hD.rows.1 hTR T' k hS' hB' hthr' hCg'
    hD.bump hbs' ts htkts hOm0 hsteer' m hm hmk (fun i hi him ↦
      ⟨(holder i hi him).1, (holder i hi him).2.2⟩)
    (fun i hi him ↦ hreal i hi (by omega))
  have hwf : (T'.bg m ts).WellFormed := by
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · obtain rfl : m = 1 := by omega
      exact wf_base T' hB' ts hts0 (hψs.mono (Icc_subset_Icc_right hts.2)) hdiff_ts
    · obtain ⟨⟨Rp, hKp, hampP, Kp, hS4p, hGp, _⟩, -, -⟩ := holder (m - 1) (by omega) (by omega)
      have hNu : Layer.NthrUniform Pr (T'.P (m - 1)).β (Cg (T'.P (m - 1)).β) ≤
          (T'.P (m - 1)).N := by
        obtain ⟨-, -, hP, hN, -⟩ := hsc (m - 1) (by omega)
        have hNm1 : T'.N (m - 1) = (T'.P (m - 1)).N := by
          simp [TowerData.N, show m - 1 ≠ 0 by omega]
        rw [← hNm1, hP, hN]
        exact (hD.nuni _ (hD.state.1.beta_dyadic (m - 1) (m - 1)
            (by omega) le_rfl (by omega)).1).trans
          (hD.thr (m - 1) (by omega) (by omega))
      have h := wf_step Cg T' (m - 1) ts (by rw [Nat.sub_add_cancel hm]; exact htIn_lt)
        (by rw [Nat.sub_add_cancel hm]; exact htmono (m - 1 - 1) (m - 1) (by omega) (by omega))
          hS4p.wf Rp Kp hS4p hGp
        hampP (hreal (m - 1) (by omega) (by omega) Rp hKp) hNu
      rwa [Nat.sub_add_cancel hm] at h
  have hera : ts - T'.tIn m ≤ 2 * Real.log (T'.N m) := by
    have hsz := TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
    have hlen' : ts - T'.t k ≤ Real.exp 0.0022 * T'.varsigma k := by rw [htk]; exact hlen
    have hς : ts - T'.t 1 ≤ 0.004 := by
      have hel := TowerEstimates.TowerData.era_length T' k ts hR'.toStateCore hlen' 2
          le_rfl (by omega)
      simp only [show 2 - 1 = 1 from rfl] at hel
      have hΛ1 := hsz.2.2.2.2.2.2.2.2.1 1 le_rfl hk
      have hσ0 : T'.sigmaFlat 0 = Real.sqrt 1e5 := by
        unfold TowerData.sigmaFlat;
            rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, hB'.normalisation]
      have hsum : ∑ k' ∈ Finset.Ico 1 (k + 1), T'.incrLambda 1 k' =
          2.621 * T'.sigmaFlat 0 * ∑ j ∈ Finset.Ico 1 (k + 1), T'.varsigma j := by
        rw [Finset.mul_sum]; rfl
      rw [hsum, hσ0] at hΛ1
      have hςpos : 0 ≤ ∑ j ∈ Finset.Ico 1 (k + 1), T'.varsigma j := Finset.sum_nonneg fun j hj ↦ by
        have hj' := Finset.mem_Ico.1 hj
        exact (hsz.2.2.2.2.2.2.2.2.2.2 j (by omega) (by omega)).1.le
      have he22 : Real.exp 0.0022 ≤ 1.0023 := by cega
      have hS : ∑ j ∈ Finset.Ico 1 (k + 1), T'.varsigma j ≤ 0.0037 := by
        simp only [TowerData.ηrel] at hΛ1
        have h1 := mul_le_mul_of_nonneg_right h316 hςpos
        nlinarith [h1]
      have h2 := mul_le_mul he22 hS hςpos (by norm_num)
      linarith [hel]
    have hfree : T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1) := by
      rw [hN1, hbase]; exact hD.free
    have hdur := hR'.dur1
    have hman := hB'.manStart1
    have hψ1 : T'.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      change (T'.P 1).steer * (T'.P 1).aPrev ^ (-(1 / 3 : ℝ)) = _
      rw [hB'.steer1, hB'.units1, hB'.normalisation]
    have hs2 : Real.sqrt 2 ≤ 1.4143 := by cega
    have hψlow : (0.00685 : ℝ) ≤ T'.psi0 1 := by
      rw [hψ1, Real.rpow_neg (by norm_num)]
      have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
      have hb : (1 / 46.42 : ℝ) ≤ ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) chain_pde_layer_gammaStar_aux_cbrt
      calc (0.00685 : ℝ) ≤ 0.318 * (1 / 46.42) := by norm_num
        _ ≤ 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := mul_le_mul ha hb (by norm_num) (by
            positivity)
    have hhold : T'.t 1 - T'.manStart 1 ≤ 1.76 := by
      refine hdur.trans ?_
      rw [hsq, div_le_iff₀ (mul_pos (by linarith [hψlow]) (by positivity))]
      nlinarith [mul_le_mul hψlow h316 (by norm_num) (by linarith [hψlow])]
    have htIn0 : 0 ≤ T'.tIn m := by rw [← ht0]; exact htmono 0 (m - 1) (by omega) (by omega)
    linarith
  have hγ1 : 1 ≤ (T'.P m).gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG₀.psi0_pos]; linarith [hG₀.psi0_le]
  have hℓ : 0 < (T'.P m).gammaStar * (T'.P m).ell ∧ (T'.P m).gammaStar * (T'.P m).ell ≤ 1 := by
    have hNpos : 0 < (T'.P m).N := Real.exp_pos _
    have hℓpos : 0 < (T'.P m).ell := Real.rpow_pos_of_pos hNpos _
    refine ⟨mul_pos (by linarith) hℓpos, ?_⟩
    obtain ⟨-, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P m).β (T'.N m) hβ0
        (hCg' m hm hmk) (hthr' m hm hmk).2
    have h0 := habsE.abs0
    have hγg : (T'.P m).gammaStar ≤ Tower.gammaStarGauge (Cg (T'.P m).β) (T'.N m) := by
      unfold Tower.gammaStarGauge Tower.gaugeP
      have h := hG₀.gammaStar
      unfold LayerParams.gauge at h
      rw [hNm]
      linarith
    have hell : (T'.P m).ell = T'.N m ^ (-(2 * (T'.P m).β)) := by unfold LayerParams.ell; rw [hNm]
    calc (T'.P m).gammaStar * (T'.P m).ell ≤ Tower.gammaStarGauge (Cg (T'.P m).β) (T'.N m) *
          (T'.P m).ell :=
          mul_le_mul_of_nonneg_right hγg hℓpos.le
      _ ≤ 1 := by rw [hell]; exact h0.trans (min_le_left _ _)
  have hH1K : T'.H1m m K.CR' ts := by rw [hKCR]; exact hH1
  have hS4of : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      S4Hyp R' (T'.P m) K :=
    fun R' hK' ↦ chain_pde_layer_s4hyp Cg Ct T' m hm ts R' hK' hwf K (by rw [hKP, hNm])
      (by rw [hKT, hNm])
      (by rw [hKCX, hNm]) (hCt _ hβ0 hβ80).1 hL3 hera hγ1 hℓ hH1K hH2 hrowsCg hrowsCt
  have hglobK : Layer.S4GlobalHyp (T'.bg m ts) (T'.P m) K := hglob K (by rw [hKP, hNm])
  have hburn : (T'.N (m - 1))⁻¹ ≤ 2 / (T'.bg m ts).sigma κ := by
    obtain ⟨-, hσT, hbT⟩ := chain_pde_layer_burnin Cg Cε Kexp T k hD.state hD.base
      (fun i hi hik ↦
        (hD.ndom _ (hD.state.1.beta_dyadic i i hi le_rfl hik).1).trans (hD.thr i hi hik))
      (fun i hi hik ↦ by grind)
      hD.jetsPrefix hD.abs10 m hm hmk (T.t k)
        (hmonoT.monotoneOn (show m - 1 ≤ k by omega) (show k ≤ k from le_rfl) (by omega))
    have hNm1 : T'.N (m - 1) = T.N (m - 1) := (hsc (m - 1) (by omega)).2.2.2.1
    have hbg : T'.bg m (T'.tIn m) = T.bg m (T'.tIn m) := by
      have htIn' : T'.tIn m = T.tIn m := by unfold TowerData.tIn; exact (hsc (m - 1) (by omega)).1
      rw [htIn']
      exact Tower.bg_eq_of_agrees T T' k hagree m (by omega)
        (hmonoT.monotoneOn (show m - 1 ≤ k by omega) (show k ≤ k from le_rfl) (by omega)) _
        (hmonoT.monotoneOn (show m - 1 ≤ k by omega) (show k ≤ k from le_rfl) (by omega))
    have hA4 : T'.Aflat4 m = T.Aflat4 m := by
      have htIn' : T'.tIn m = T.tIn m := by unfold TowerData.tIn; exact (hsc (m - 1) (by omega)).1
      unfold TowerData.Aflat4 TowerData.Glt; rw [hbg, htIn']
    have hσ' : (T'.bg m ts).sigma κ = Real.sqrt (κ * T'.Aflat4 m) := by
      unfold Background.sigma; rw [hAf ts htIn_ts]
    rw [hσ', hA4, ← hσT, hNm1]; exact hbT
  have hrampEnd : (T'.bg m ts).tIn + (T'.N (m - 1))⁻¹ ≤ T'.t m := hR'.ramp_end m hm hmk
  obtain ⟨hthr4, -⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P m).β (T'.N m) hβ0
      (hCg' m hm hmk) (hthr' m hm hmk).2
  have hspec := Tower.thr4_spec Pr Cg Kexp (T'.P m).β
  have hN49 : Classical.choose (Layer.exists_stageOutput Pr (T'.P m).β (Cg (T'.P m).β)) ≤
      (T'.P m).N := by linarith
  have hN48 : Classical.choose (Layer.cnorm_good_forces_le Pr (T'.P m).β (Cg (T'.P m).β)) ≤
      (T'.P m).N := by
    linarith
  have hforce : T'.ForceOKAt m ts := by
    intro R' hK' t ht
    exact Classical.choose_spec (Layer.cnorm_good_forces_le Pr (T'.P m).β (Cg (T'.P m).β))
        (T'.P m) rfl hN48 R'
        K (T'.N (m - 1))
      hGK (hS4of R' hK') hglobK (hampOf R' hK') hD.pot (hrampOf R' hK') hburn t ht
  have hsizes : ∀ R' : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R' →
      ∃ tv' : ℝ, Layer.StageOutput Pr (T'.P m) (T'.bg m ts) R' (T'.N (m - 1)) tv' (T'.t m)
        (CszOf Pr (T'.P m).β (Cg (T'.P m).β)) (CshOf Pr (T'.P m).β (Cg (T'.P m).β)) := by
    intro R' hK'
    exact ⟨tv, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Layer.exists_stageOutput Pr (T'.P m).β (Cg (T'.P m).β)))) (T'.P m) rfl hN49 R' K (T'.N (m -
        1)) tv (T'.t m)
      hGK (hS4of R' hK') hglobK (hampOf R' hK') hD.pot (hrampOf R' hK') (hselOf R' hK')
        (hΛOf R' hK') hburn hrampEnd⟩
  exact ⟨⟨⟨R, hK, hampOf R hK, K, hS4of R hK, hGK, hglobK⟩, hforce⟩, hsizes⟩

/-- The partial differential equation records and the size records of a partial run at time `ts`. -/
theorem chain_pde {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hcond : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s)
    (hsteer : ∀ u ∈ Icc (T.t k) ts, |deriv T'.ψ u| ≤ 1)
    (hlen : ts - T.t k ≤ Real.exp 0.0022 * T'.varsigma k)
    (CR' : ℕ → ℝ) (hCR'pos : ∀ m, 1 ≤ m → m ≤ k → 0 < CR' m)
    (hCR'le : ∀ m, 1 ≤ m → m ≤ k → CR' m ≤ (T'.P m).gauge (Cg (T'.P m).β))
    (hH1 : ∀ m, 1 ≤ m → m ≤ k → T'.H1m m (CR' m) ts) (hH2 : ∀ m, 1 ≤ m → m ≤ k → T'.H2m m ts)
    (hamp : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.tIn m) ts,
      0 ≤ T'.growth m u ∧ T'.growth m u * (T'.P m).thetaSeed ≤ 2 * (T'.P m).thetaPark)
    (tv : ℕ → ℝ) (htv : ∀ m, 1 ≤ m → m ≤ k → T'.tIn m < tv m ∧ tv m < T'.t m)
    (hramp3 : ∀ m, 1 ≤ m → m ≤ k →
      ∀ t ∈ Icc (T'.tIn m) (T'.tIn m + (T'.N (m - 1))⁻¹), ‖T'.Rhat m t (T'.tIn m)‖ ≤ Real.exp 3)
    (hsel : ∀ m, 1 ≤ m → m ≤ k → MonotoneOn (T'.growth m) (Icc (tv m) (T'.t m)) ∧
      (∀ t ∈ Ico (tv m) (T'.t m), 0 < T'.whatD m t) ∧ T'.whatD m (T'.t m) = 0)
    (hΛ : ∀ m, 1 ≤ m → m ≤ k → Real.exp (T'.P m).Λ = T'.growth m (T'.t m)) :
    StagePDE Cg T' k ts ∧ StageSizes Cg T' k ts := by
  have key : ∀ n : ℕ, ∀ m, 1 ≤ m → m ≤ k → m ≤ n →
      ((∃ R : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R ∧ Layer.AmpBound (T'.P m) R ∧
          ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
          GaugeHyp κ (T'.P m) (T'.bg m ts) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
            Layer.S4GlobalHyp (T'.bg m ts) (T'.P m) K) ∧
        T'.ForceOKAt m ts) ∧
      ∀ R : RecipeKin κ (T'.P m).M (T'.bg m ts), T'.IsKinOn m ts R →
        ∃ tv' : ℝ, Layer.StageOutput Pr (T'.P m) (T'.bg m ts) R (T'.N (m - 1)) tv' (T'.t m)
          (CszOf Pr (T'.P m).β (Cg (T'.P m).β)) (CshOf Pr (T'.P m).β (Cg (T'.P m).β)) := by
    intro n
    induction n with
    | zero => intro m hm _ hmn; omega
    | succ n ih =>
      intro m hm hmk hmn
      exact chain_pde_layer NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' ts hts hcond
          hsteer hlen m hm hmk
        (fun i hi him ↦ by grind)
        (CR' m) (hCR'pos m hm hmk) (hCR'le m hm hmk) (hH1 m hm hmk) (hH2 m hm hmk) (hamp m hm hmk)
        (tv m) (htv m hm hmk) (hramp3 m hm hmk) (hsel m hm hmk) (hΛ m hm hmk)
  exact ⟨fun m hm hmk ↦ (key k m hm hmk hmk).1, fun i hi hik R hR ↦ (key k i hi hik hik).2 R hR⟩

/-- The analytic rows for the child of the selected run. -/
private theorem theoremH_child_aux_rows {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Ioc (T.t k) t₁)
    (hpde : StagePDE Cg T' k ts) (hsizes : StageSizes Cg T' k ts)
    (hsteer : ∀ u ∈ Icc (T.t k) ts, |deriv T'.ψ u| ≤ 1)
    (hOm0 : ∀ u ∈ Icc (T.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0))
    (hNk1 : Nrow βnext ≤ T'.N (k + 1))
    (hgk : Real.exp 1 ≤ T'.N k ∧
      T'.N k ≤ (Real.log (T'.N (k + 1)) / (2 * βnext)) ^ (4 / (T'.P k).β) ∧
      T'.N k ^ 2 ≤ T'.N (k + 1))
    (Ct : ℝ → ℝ)
    (hTR : TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow) :
    (∀ u ∈ Icc (T'.tIn (k + 1)) ts,
      ∀ j ≤ (T'.P (k + 1)).m0 + 2 + ((T'.P (k + 1)).M + 1) * (2 * (T'.P (k + 1)).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦
        (T'.bg (k + 1) ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N (k + 1)) ^ Cg (T'.P (k + 1)).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg (k + 1) ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N (k + 1)) ^ Cg (T'.P (k + 1)).β) ^ (j + 1))) ∧
    (∀ u ∈ Icc (T'.tIn (k + 1)) ts,
      ∀ j ≤ (T'.P (k + 1)).m0 + 2 + ((T'.P (k + 1)).M + 1) * (2 * (T'.P (k + 1)).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦
        (T'.bg (k + 1) ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T'.N (k + 1)) ^ Ct (T'.P (k + 1)).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T'.bg (k + 1) ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T'.N (k + 1)) ^ Ct (T'.P (k + 1)).β) ^ (j + 1))) ∧
    (∀ K : S4Const, K.P = Real.log (T'.N (k + 1)) ^ Cg (T'.P (k + 1)).β →
      Layer.S4GlobalHyp (T'.bg (k + 1) ts) (T'.P (k + 1)) K) := by
  obtain ⟨hagree, -, -, -, ⟨hψs, -, hψ₁⟩, -, -⟩ :=
    TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext t₁ hrun
  have hβ' : (T'.P (k + 1)).β = βnext := hrun.2.1
  have hκ := hD.kpos
  have hk := hD.hk
  have hS' : T'.State Cg k := state_transport Cg T T' k hagree hD.state
  have hR' := hS'.1
  have hmonoT : StrictMonoOn T.t {i | i ≤ k} := hD.state.1.t_mono
  obtain ⟨hsc, -, -, hbase⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hagree hmonoT
  have htk : T'.t k = T.t k := (hsc k le_rfl).1
  have ht0 : T'.t 0 = 0 := hR'.t_zero
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hR'.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T'.tIn (k + 1) = T'.t k := rfl
  have htkts : T'.t k ≤ ts := by rw [htk]; exact hts.1.le
  have htk0 : 0 ≤ T'.t k := by rw [← ht0]; exact htmono 0 k (by omega) le_rfl
  have hts0 : 0 < ts := by rw [← htk] at hts; linarith [hts.1]
  have hNk1eq : T'.N (k + 1) = (T'.P (k + 1)).N := by simp [TowerData.N]
  obtain ⟨hβk0, hβk80, -⟩ := hR'.beta_dyadic k k hk le_rfl le_rfl
  have hPk : T'.P k = T.P k := (hsc k le_rfl).2.2.1
  have hβn0 : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβn80 : βnext ≤ 1 / 80 := by
    rcases hD.beta with h | h <;> rw [h, ← hPk] <;> linarith
  have hβnd : ∃ h0 : ℕ, (T'.P k).β = 2 ^ h0 * βnext := by
    rcases hD.beta with h | h
    · exact ⟨0, by rw [h, hPk]; simp⟩
    · exact ⟨1, by rw [h, hPk]; ring⟩
  have hthr' : ∀ i, 1 ≤ i → i ≤ k →
      Nrow (T'.P i).β ≤ T'.N i ∧ Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β ≤ T'.N i := by
    intro i hi hik
    obtain ⟨-, -, hP, hN, -⟩ := hsc i hik
    rw [hP, hN]
    have hβ := (hD.state.1.beta_dyadic i i hi le_rfl hik).1
    exact ⟨(hD.nrow _ hβ).trans (hD.thr i hi hik), (hD.ndom _ hβ).trans (hD.thr i hi hik)⟩
  have hCg' : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ Cg (T'.P i).β := by
    intro i hi hik
    obtain ⟨hb0, hb80, -⟩ := hR'.beta_dyadic i i hi le_rfl hik
    have h := hD.cg _ hb0 hb80
    have : 0 ≤ 8 / (T'.P i).β := by positivity
    linarith
  have hlogmono := chain_pde_layer_rows_aux_logmono Cg T' k hS'
  set L := Real.log (T'.N (k + 1)) with hLdef
  have hNk1le : Real.log (T'.N k) ≤ L := by
    have h1 := (hlogmono k k hk le_rfl le_rfl).1
    have h0 : 0 ≤ Real.log (T'.N k) := Real.log_nonneg h1
    have : Real.log (T'.N k ^ 2) ≤ Real.log (T'.N (k + 1)) :=
      Real.log_le_log (by positivity) hgk.2.2
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hlogle : ∀ i, 1 ≤ i → i ≤ k → Real.log (T'.N i) ≤ L := fun i hi hik ↦
    (hlogmono i k hi hik le_rfl).2.trans hNk1le
  have hN1 : T'.N 1 = T.N 1 := (hsc 1 hk).2.2.2.1
  have hsq : Real.sqrt (κ * T'.base.A0) = Real.sqrt 1e5 := by rw [hB'.normalisation]
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨hbsN0, hbsA0, hbsσ⟩ := hD.basesmall
  have hbs1 : T'.base.N0 ≤ Real.log (T'.N 1) ∧ T'.base.A0 ≤ Real.log (T'.N 1) ∧
      Real.sqrt (κ * T'.base.A0) ≤ Real.log (T'.N 1) := by
        rw [hN1, hbase]; exact ⟨hbsN0, hbsA0, hbsσ⟩
  have hL1L : Real.log (T'.N 1) ≤ L := hlogle 1 le_rfl hk
  have hL2 : 2 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hA2 : 2 ≤ L ∧ T'.base.N0 ≤ L ∧ T'.base.A0 ≤ L ∧ Real.sqrt (κ * T'.base.A0) ≤ L ∧
      ∀ u ∈ Icc (T'.tIn (k + 1)) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) :=
    ⟨hL2, hbs1.1.trans hL1L, hbs1.2.1.trans hL1L, hbs1.2.2.trans hL1L, fun u hu ↦
      hOm0 u (by rw [← htk]; exact hu)⟩
  have hA3 : ∀ u ∈ Icc (T'.tIn (k + 1)) ts, |deriv T'.ψ u| ≤ L := fun u hu ↦
    (hsteer u (by rw [← htk]; exact hu)).trans hL1
  have hdiff_ts : DifferentiableAt ℝ T'.ψ ts := by
    rcases eq_or_lt_of_le hts.2 with h | h
    · rw [h]; exact hψ₁
    · exact (hψs.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds hts0 h)
  have hrun' := BoussinesqBlowup.Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun
      hmonoT.monotoneOn ⟨hts.1.le, hts.2⟩ hdiff_ts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hkinR⟩ := hrun'
  have hreal : ∀ i, 1 ≤ i → i ≤ k → ∀ R' : RecipeKin κ (T'.P i).M (T'.bg i ts), T'.IsKinOn i ts R' →
      ∀ t' ∈ Icc (T'.tIn i) ts, ∀ x,
        T'.θL i t' x = Layer.thetaLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x ∧
        T'.omL i t' x = Layer.omegaLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x ∧
        T'.uL i t' x = Layer.uLayer Pr (T'.P i) R' (T'.N (i - 1)) t' x := by
    intro i hi hik R' hK' t' ht' x
    obtain ⟨Ri, hKi, hli⟩ := hkinR i hi (by omega)
    obtain ⟨h1, h2, h3, -, -⟩ :=
      Tower.layer_congr_of_isKinOn T' i ts (T'.N (i - 1)) Ri R' hKi hK' t' ht' x
    obtain ⟨a, b, c'⟩ := hli t' ht' x
    exact ⟨a.trans h1, b.trans h2, c'.trans h3⟩
  have hlayer : ∀ i, 1 ≤ i → i < k + 1 → ∀ u ∈ Icc (T'.tIn (k + 1)) ts,
      (1 ≤ (T'.bg i u).Aflat ∧
        tsupport (T'.θL i u) ⊆ Metric.closedBall (0 : R2) L ∧ tsupport (T'.omL i u) ⊆
          Metric.closedBall (0 : R2) L ∧
        ∀ j ≤ (T'.P (k + 1)).m0 + 2 + ((T'.P (k + 1)).M + 1) * (2 * (T'.P (k + 1)).M + 2),
          Analysis.cnorm j (T'.θL i u) ≤ ENNReal.ofReal
            (CszOf Pr (T'.P i).β (Cg (T'.P i).β) j * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
              (Cg (T'.P i).β) j *
              (T'.P i).thetaPark * T'.N i ^ (j : ℝ)) ∧
          Analysis.cnorm j (T'.omL i u) ≤ ENNReal.ofReal
            (CszOf Pr (T'.P i).β (Cg (T'.P i).β) j * Real.log (T'.N i) ^ CszOf Pr (T'.P i).β
              (Cg (T'.P i).β) j *
              (T'.bg i u).nu κ (T'.N i) * (T'.P i).thetaPark * T'.N i ^ (j : ℝ))) ∧
      (T'.uL i u = biotSavart (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.omL i u) ∧ ContDiff ℝ ∞ (T'.θL i u)) ∧
      (Real.exp 1 ≤ T'.N i ∧ Nrow (T'.P i).β ≤ T'.N i ∧
        T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧ T'.N i ^ 2 ≤ T'.N (i + 1) ∧
        0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P (k + 1)).β) := by
    intro i hi hik1 u hu
    have hik : i ≤ k := by omega
    obtain ⟨⟨Ri, hKi, _, Ki, hS4i, hGi, _⟩, -⟩ := hpde i hi hik
    obtain ⟨tvi, hout⟩ := hsizes i hi hik Ri hKi
    have hNi : T'.N i = (T'.P i).N := by simp [TowerData.N, show i ≠ 0 by omega]
    have htIni : T'.tIn i ≤ T'.tIn (k + 1) := htmono (i - 1) k (by omega) le_rfl
    have hu' : u ∈ Icc (T'.bg i ts).tIn (T'.bg i ts).τ := ⟨htIni.trans hu.1, hu.2⟩
    have hlink := hreal i hi hik Ri hKi u hu'
    have hθ : T'.θL i u = Layer.thetaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).1
    have hω : T'.omL i u = Layer.omegaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).2.1
    have huL : T'.uL i u = Layer.uLayer Pr (T'.P i) Ri (T'.N (i - 1)) u :=
      funext fun x ↦ (hlink x).2.2
    have hAf : ∀ τ, T'.tIn i ≤ τ → (T'.bg i τ).Aflat = T'.Aflat4 i := fun τ hτ ↦ by
      simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G, TowerData.bg,
          min_self, min_eq_left hτ]
    have hAfu : (T'.bg i u).Aflat = (T'.bg i ts).Aflat := by grind
    have hnu : (T'.bg i u).nu κ (T'.N i) = (T'.bg i ts).nu κ (T'.N i) := by
      unfold Background.nu; rw [hAfu]
    obtain ⟨hβi0, hβi80, hdyk⟩ := hR'.beta_dyadic i k hi hik le_rfl
    obtain ⟨hthr4, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P i).β (T'.N i) hβi0
        (hCg' i hi hik)
      (hthr' i hi hik).2
    have hspec := Tower.thr4_spec Pr Cg Kexp (T'.P i).β
    have hγℓ : (T'.P i).gammaStar * (T'.P i).ell ≤ L := by
      have h0 := habsE.abs0
      have hγ : (T'.P i).gammaStar ≤ Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i) := by
        unfold Tower.gammaStarGauge Tower.gaugeP
        have h := hGi.gammaStar
        unfold LayerParams.gauge at h
        rw [hNi]
        have hg0 : 0 ≤ Real.log (T'.P i).N ^ Cg (T'.P i).β := le_trans (by
          have := hGi.psi0_pos; unfold LayerParams.gammaStar; positivity) h
        linarith
      have hell : (T'.P i).ell = T'.N i ^ (-(2 * (T'.P i).β)) := by unfold LayerParams.ell; rw [hNi]
      have hℓ0 : 0 ≤ (T'.P i).ell := by
        rw [hell]; exact Real.rpow_nonneg (by rw [hNi]; exact (Real.exp_pos _).le) _
      have h1 : Layer.ell0' (Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i))
          (Tower.gaugeP (Cg (T'.P i).β) (T'.N i)) ≤ 1 :=
        min_le_left _ _
      calc (T'.P i).gammaStar * (T'.P i).ell ≤ Tower.gammaStarGauge (Cg (T'.P i).β) (T'.N i) *
            (T'.P i).ell :=
            mul_le_mul_of_nonneg_right hγ hℓ0
        _ ≤ 1 := by rw [hell]; exact h0.trans h1
        _ ≤ L := hL1
    have hps :=
      Classical.choose_spec (Layer.piece_smooth Pr (T'.P i).β (Cg (T'.P i).β)) (T'.P i) rfl
      (by rw [← hNi]; exact hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hthr4) Ri Ki
        (T'.N (i - 1)) hGi hS4i
    have hXs : ContDiff ℝ ∞ (Ri.X u) := Layer.uLayer_decay_X_aux Ri u
    have hθs : ContDiff ℝ ∞ (Layer.thetaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
      unfold Layer.thetaLayer
      refine ContDiff.sum fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        have hz :
            (fun x ↦ Layer.Pres2.realTh Ri.X (T'.P i).N
              (Layer.piece Pr (T'.P i) Ri (T'.N (i - 1)) 0) u x) =
            fun _ ↦ 0 := by
          funext x; simp [Layer.piece, Layer.pieceFam, Layer.Pres2.realTh,
              Layer.Pres2.zero, Analysis.Pres.zero]
        rw [hz]; exact contDiff_const
      · exact (Layer.corrector_residual_small_realTh_aux Ri (T'.P i).N _ u (fun l q ↦
            (hps j hpos u hu' l q).1)).1
    have hωs : ContDiff ℝ ∞ (Layer.omegaLayer Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
      have h1 : ContDiff ℝ ∞ (Layer.omegaPieces Pr (T'.P i) Ri (T'.N (i - 1)) u) := by
        unfold Layer.omegaPieces
        refine ContDiff.sum fun j _ ↦ ?_
        rcases Nat.eq_zero_or_pos j with h0 | hpos
        · subst h0
          have hz :
              (fun x ↦ Layer.Pres2.realOm Ri.X (T'.P i).N
                (Layer.piece Pr (T'.P i) Ri (T'.N (i - 1)) 0) u x) =
              fun _ ↦ 0 := by
            funext x; simp [Layer.piece, Layer.pieceFam, Layer.Pres2.realOm,
                Layer.Pres2.zero, Analysis.Pres.zero]
          rw [hz]; exact contDiff_const
        · unfold Layer.Pres2.realOm
          refine ContDiff.sum fun l _ ↦ ContDiff.sum fun q _ ↦ ?_
          obtain ⟨-, ⟨hs, -⟩, -⟩ := hps j hpos u hu' l q
          exact hs.mul (Real.contDiff_cos.comp ((contDiff_const.mul hXs).add contDiff_const))
      unfold Layer.omegaLayer
      exact h1.add (contDiff_const.mul Pr.hχc.smooth)
    have hpair : T'.N i ≤ (L / (2 * (T'.P (i + 1)).β)) ^ (4 / (T'.P i).β) ∧
        T'.N i ^ 2 ≤ T'.N (i + 1) := by
      rcases Nat.lt_or_ge i k with hlt | hge
      · obtain ⟨-, hii, -, hiv⟩ := hR'.S7_gauge i hi (by omega)
        have hβ1 := (hR'.beta_dyadic (i + 1) (i + 1) (by omega) le_rfl (by omega)).1
        have hl0 : 0 ≤ Real.log (T'.N (i + 1)) :=
          Real.log_nonneg (hlogmono (i + 1) (i + 1) (by omega) le_rfl (by omega)).1
        refine ⟨hii.trans (Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (hlogle (i + 1) (by omega) (by omega)) (by positivity))
            (by positivity)), ?_⟩
        have hNi0 : 0 < T'.N i := by linarith [(hlogmono i i hi le_rfl hik).1]
        have hNi1 : 0 < T'.N (i + 1) := by
          linarith [(hlogmono (i + 1) (i + 1) (by omega) le_rfl (by omega)).1]
        calc T'.N i ^ 2 = Real.exp (2 * Real.log (T'.N i)) := by
              rw [show (2 : ℝ) * Real.log (T'.N i) = Real.log (T'.N i) +
                  Real.log (T'.N i) by ring, Real.exp_add,
                Real.exp_log hNi0, sq]
          _ ≤ Real.exp (Real.log (T'.N (i + 1))) := Real.exp_le_exp.2 hiv
          _ = T'.N (i + 1) := Real.exp_log hNi1
      · obtain rfl : i = k := le_antisymm hik hge
        rw [hβ']
        exact ⟨hgk.2.1, hgk.2.2⟩
    have hdy : ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P (k + 1)).β := by
      obtain ⟨h1, e1⟩ := hdyk
      obtain ⟨h0, e0⟩ := hβnd
      exact ⟨h1 + h0, by rw [e1, e0, hβ', pow_add]; ring⟩
    refine ⟨⟨?_, ?_, ?_, fun j _ ↦ ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hAfu]; exact hGi.Aflat.1
    · rw [hθ]; exact (hout.supp_th u hu').trans (Metric.closedBall_subset_closedBall hγℓ)
    · rw [hω]
      refine (hout.supp_om u hu').trans (Set.union_subset (Metric.closedBall_subset_closedBall hγℓ)
        (hD.bump.trans (Metric.closedBall_subset_closedBall hL1)))
    · rw [hθ, hNi]; exact hout.size_th j u hu'
    · rw [hω, hnu, hNi]; exact hout.size_om j u hu'
    · rw [huL, hω]; rfl
    · rw [hω]; exact hωs
    · rw [hθ]; exact hθs
    · exact ⟨by rw [hNi]; exact hGi.N_ge, (hthr' i hi hik).1, hpair.1, hpair.2, hβi0, hβi80, hdy⟩
  have a1 : Nrow (T'.P (k + 1)).β ≤ T'.N (k + 1) := by rw [hβ']; exact hNk1
  have hβc0 : 0 < (T'.P (k + 1)).β := by rw [hβ']; exact hβn0
  have hβc80 : (T'.P (k + 1)).β ≤ 1 / 80 := by rw [hβ']; exact hβn80
  have htIn0 : 0 ≤ T'.tIn (k + 1) := htk0
  have hold := fun i hi him u hu ↦ (hlayer i hi him u hu).1
  have hreal' := fun i hi him u hu ↦ (hlayer i hi him u hu).2.1
  have hsch := fun i hi him ↦ (hlayer i hi him (T'.tIn (k + 1)) ⟨le_rfl, htkts⟩).2.2
  have hbgr := hD.rows.1 T' (k + 1) ts (by omega) hB' a1 hβc0 hβc80 htIn0 hA2 hA3 hold
      hreal' hD.pot hsch
  have htr := hTR T' (k + 1) ts (by omega) hB' a1 hβc0 hβc80 htIn0 hA2 hA3 hold hreal' hD.pot hsch
  exact ⟨hbgr.1, htr, hbgr.2⟩

/-- The base shear rate of `T'` stays within `3.3` times the base rate along stage `k`. -/
theorem abs_Om0_le_of_stageCond {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateCore k) {ts : ℝ}
    (hcar : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s) :
    ∀ u ∈ Icc (T.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := by
  have hκ : 0 < κ := hSR.kappa_pos
  intro u hu
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have hcond := hcar u hu
  have ht0' : T'.t 0 = T.t 0 := (hA.times 0 (Nat.zero_le _)).1
  have ht1' : T'.t 1 = T.t 1 := (hA.times 1 hk).1
  have htIn0 : T'.tIn 0 ≤ u := by
    change T'.t (0 - 1) ≤ u; rw [show (0 : ℕ) - 1 = 0 from rfl, ht0']
    exact (hmonoT 0 k (Nat.zero_le _) le_rfl).trans hu.1
  have ht1 : T'.t 1 ≤ u := by rw [ht1']; exact (hmonoT 1 k hk le_rfl).trans hu.1
  have hclock : T'.clock 0 u ∈ Icc (2.12 : ℝ) 2.467 := by
    rcases Nat.lt_or_ge 1 k with h2 | h1
    · exact (hcond.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
    · exact (hcond.2.1 0 (by omega)).clock u ⟨htIn0, le_rfl⟩ ht1
  have hA0pos : 0 < T'.base.A0 := lt_of_lt_of_le one_pos T'.base.A0_ge
  have hS2 : T'.sigmaS2 0 = Real.sqrt (κ * T'.base.A0) := by
    unfold TowerData.sigmaS2; rw [chain_drive_man_budget_aux_Agrad0]
  have hpos : 0 < Real.sqrt (κ * T'.base.A0) := Real.sqrt_pos.2 (mul_pos hκ hA0pos)
  have hcl : T'.clock 0 u = T'.Om0 u / Real.sqrt (κ * T'.base.A0) := by
    unfold TowerData.clock; rw [hS2]; simp [TowerData.Omega]
  rw [hcl] at hclock
  obtain ⟨h1, h2⟩ := hclock
  rw [le_div_iff₀ hpos] at h1
  rw [div_le_iff₀ hpos] at h2
  rw [abs_le]; constructor <;> nlinarith

/-- The base vorticity stays at most `3.3 sqrt (κ A0)` along a run with its records. -/
private theorem theoremH_child_aux_Om0 {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hA : T.AgreesUpTo T' k) (hSR : T.StateRed k) {ts : ℝ}
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s) :
    ∀ u ∈ Icc (T.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  exact abs_Om0_le_of_stageCond T T' k hk hA hSR.toStateCore fun s hs ↦ (hrec s hs).1

/-- The site jet bounds of the child, from the jet row. -/
private theorem theoremH_child_aux_jets {κ : ℝ} {Pr : Profiles} (hκ : 0 < κ) (Cg Cε Nrow : ℝ → ℝ)
    (hR1 : R1primeRow (κ := κ) (Pr := Pr) Cg Cε Nrow) (hP : PotentialTheoryR2)
    (T' : TowerData κ Pr) (k : ℕ)
    (hNrow : Nrow (T'.P (k + 1)).β ≤ T'.N (k + 1)) (hNk : 0 < T'.N k)
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1)))) (K : S4Const)
    (hK : T'.IsKinOn (k + 1) (T'.t (k + 1)) R)
    (hS4 : S4Hyp R (T'.P (k + 1)) K)
    (hGK : GaugeHyp κ (T'.P (k + 1)) (T'.bg (k + 1) (T'.t (k + 1))) K (T'.N k)
      (Cg (T'.P (k + 1)).β))
    (hGl : Layer.S4GlobalHyp (T'.bg (k + 1) (T'.t (k + 1))) (T'.P (k + 1)) K)
    (hAmp : Layer.AmpBound (T'.P (k + 1)) R)
    (hreal : ∀ t' ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)), ∀ x,
      T'.θL (k + 1) t' x = Layer.thetaLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) t' x ∧
      T'.omL (k + 1) t' x = Layer.omegaLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) t' x ∧
      T'.uL (k + 1) t' x = Layer.uLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) t' x)
    {tk : ℝ} (htIn : T'.tIn (k + 1) = tk) (hIL : T'.IntervalL (k + 1) tk (T'.t (k + 1)))
    (hlam : (T'.P (k + 1)).Λ = Real.log (T'.growth (k + 1) (T'.t (k + 1))))
    (hgrowth : 0 < T'.growth (k + 1) (T'.t (k + 1)))
    (hW3lo : 3.2 ≤ T'.psi0 (k + 1) * ‖T'.xiN (k + 1) (T'.t (k + 1))‖)
    (hψ : T'.psi0 (k + 1) ≤ 1 / 100)
    (hrampEnd : T'.tIn (k + 1) + (T'.N k)⁻¹ ≤ T'.t (k + 1)) (htk : tk < T'.t (k + 1)) :
    SiteJetBounds T' (T'.epsJ Cε) (k + 1) (T'.t (k + 1)) := by
  have hN1eq : T'.N (k + 1) = (T'.P (k + 1)).N := by simp [TowerData.N]
  have hkk : (k + 1) - 1 = k := by omega
  have hβpos : 0 < (T'.P (k + 1)).β := (T'.P (k + 1)).β_pos
  have hβle : (T'.P (k + 1)).β ≤ 1 / 80 := (T'.P (k + 1)).β_le
  have hNprev : 0 < T'.N ((k + 1) - 1) := by rw [hkk]; exact hNk
  have htIn_le : T'.tIn (k + 1) ≤ (T'.t (k + 1)) := by rw [htIn]; exact htk.le
  have hramp : T'.tIn (k + 1) + (T'.N ((k + 1) - 1))⁻¹ ≤ (T'.t (k + 1)) := by
    rw [hkk]; exact hrampEnd
  have hOm : |T'.Omega (k + 1) (T'.t (k + 1))| ≤ 3.3 * T'.sigmaFlat (k + 1) :=
    hIL.Omega_le (T'.t (k + 1)) ⟨htk.le, le_rfl⟩ le_rfl
  obtain ⟨hθL, homL, huL⟩ :
      (∀ x, T'.θL (k + 1) (T'.t (k + 1)) x =
        Layer.thetaLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) (T'.t (k + 1)) x) ∧
      (∀ x, T'.omL (k + 1) (T'.t (k + 1)) x =
        Layer.omegaLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) (T'.t (k + 1)) x) ∧
      (T'.uL (k + 1) (T'.t (k + 1)) =
        Layer.uLayer Pr (T'.P (k + 1)) R (T'.N ((k + 1) - 1)) (T'.t (k + 1))) :=
    ⟨fun x ↦ (hreal _ ⟨htIn_le, le_rfl⟩ x).1, fun x ↦ (hreal _ ⟨htIn_le, le_rfl⟩ x).2.1,
      funext fun x ↦ (hreal _ ⟨htIn_le, le_rfl⟩ x).2.2⟩
  have hNpos : 0 < T'.N (k + 1) := by rw [hN1eq]; exact Real.exp_pos _
  have hmb : ((T'.P (k + 1)).m0 : ℝ) + (T'.P (k + 1)).β ≠ 0 := by positivity
  have hseedG : (T'.P (k + 1)).thetaSeed * T'.growth (k + 1) (T'.t (k + 1)) =
      T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β) := by
    rw [← Real.exp_log hgrowth, ← hlam, hN1eq]
    unfold LayerParams.thetaSeed LayerParams.N
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; field_simp; ring
  have hrampv : T'.ramp (k + 1) (T'.t (k + 1)) = 1 := by
    change Pr.wb (T'.N ((k + 1) - 1) * ((T'.t (k + 1)) - T'.tIn (k + 1))) = 1
    apply Pr.hw.one
    rw [hkk]
    calc (1 : ℝ) = T'.N k * (T'.N k)⁻¹ := by field_simp
      _ ≤ T'.N k * ((T'.t (k + 1)) - T'.tIn (k + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hNk.le
  have hΘ : T'.Theta (k + 1) (T'.t (k + 1)) = -(T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β)) := by
    have : T'.Theta (k + 1) (T'.t (k + 1)) =
        TowerData.sgnAmp * (T'.ramp (k + 1) (T'.t (k + 1)) * (T'.P (k + 1)).thetaSeed *
          T'.growth (k + 1) (T'.t (k + 1))) := by
      rfl
    rw [this, hrampv, one_mul, hseedG, TowerData.sgnAmp]; ring
  have hAflat1 : T'.Aflat (k + 1) =
      T'.N (k + 1) ^ (T'.P (k + 1)).β * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ := by
    change |T'.Theta (k + 1) (T'.t (k + 1))| * ‖T'.N (k + 1) • T'.xiN (k + 1) (T'.t (k + 1))‖ = _
    rw [hΘ, abs_neg, abs_of_nonneg (Real.rpow_nonneg hNpos.le _), norm_smul,
        Real.norm_of_nonneg hNpos.le]
    have : T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β) * T'.N (k + 1) =
        T'.N (k + 1) ^ (T'.P (k + 1)).β := by
      rw [mul_comm, ← Real.rpow_one_add' hNpos.le (by linarith)]; congr 1; ring
    calc T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β) * (T'.N (k + 1) * ‖T'.xiN (k + 1) (T'.t (k + 1))‖)
        = (T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β) * T'.N (k + 1)) *
          ‖T'.xiN (k + 1) (T'.t (k + 1))‖ := by ring
      _ = _ := by rw [this]
  have hψpos : 0 < T'.psi0 (k + 1) := hGK.psi0_pos
  have hAf : 4 * T'.N (k + 1) ^ (T'.P (k + 1)).β ≤ T'.Aflat (k + 1) := by
    rw [hAflat1]; nlinarith [Real.rpow_nonneg hNpos.le (T'.P (k + 1)).β]
  have hAf1 : 1 ≤ T'.Aflat (k + 1) := by
    have hN1 : 1 ≤ T'.N (k + 1) := by
      rw [hN1eq]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hGK.N_ge
    have : 1 ≤ T'.N (k + 1) ^ (T'.P (k + 1)).β := Real.one_le_rpow hN1 hβpos.le
    linarith
  have hgrowthR : R.growth (T'.t (k + 1)) = T'.growth (k + 1) (T'.t (k + 1)) := by
    change R.Rhat (T'.t (k + 1)) (T'.tIn (k + 1)) (e 0) 0 =
        T'.Rhat (k + 1) (T'.t (k + 1)) (T'.tIn (k + 1)) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn (k + 1)) ⟨le_rfl, htIn_le⟩ (T'.t (k + 1)) ⟨htIn_le, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ := hAmp (T'.t (k + 1)) (show (T'.t (k + 1)) ∈
      Icc (T'.bg (k + 1) (T'.t (k + 1))).tIn
      (T'.bg (k + 1) (T'.t (k + 1))).τ from ⟨htIn_le, le_rfl⟩)
  rw [hgrowthR] at hg0 hg2
  have hseedpos : 0 < (T'.P (k + 1)).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hθle : |T'.Theta (k + 1) (T'.t (k + 1))| ≤ 2 * (T'.P (k + 1)).thetaPark := by
    have hfun : T'.Theta (k + 1) (T'.t (k + 1)) =
        TowerData.sgnAmp * (T'.ramp (k + 1) (T'.t (k + 1)) * (T'.P (k + 1)).thetaSeed *
          T'.growth (k + 1) (T'.t (k + 1))) := by
      rfl
    rw [hfun, hrampv, TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul, one_mul,
      abs_of_nonneg (mul_nonneg hseedpos.le hg0)]
    calc (T'.P (k + 1)).thetaSeed * T'.growth (k + 1) (T'.t (k + 1)) =
          T'.growth (k + 1) (T'.t (k + 1)) * (T'.P (k + 1)).thetaSeed := by ring
      _ ≤ 2 * (T'.P (k + 1)).thetaPark := hg2
  have hgauge : (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) = T'.gaugeJ Cg (k + 1) := by rfl
  have hA4 : 1 ≤ (T'.bg (k + 1) (T'.t (k + 1))).Aflat ∧ (T'.bg (k + 1) (T'.t (k + 1))).Aflat ≤
      T'.gaugeJ Cg (k + 1) := by rw [← hgauge]; exact hGK.Aflat
  obtain ⟨hc1, hc2⟩ := chain_jets_aux_cmp (θ := T'.Theta (k + 1) (T'.t (k + 1))) hκ hA4
      hNpos hAf hAf1 hθle
    (by rw [hN1eq]; rfl : (T'.P (k + 1)).thetaPark = T'.N (k + 1) ^ (-1 + (T'.P (k + 1)).β))
  have hc1' : (T'.bg (k + 1) (T'.t (k + 1))).nu κ (T'.N (k + 1)) *
      |T'.Theta (k + 1) (T'.t (k + 1))| ≤
      T'.N (k + 1) ^ ((T'.P (k + 1)).β / 2) * T'.gaugeJ Cg (k + 1) * T'.sigmaFlat (k + 1) := by
    unfold Background.nu TowerData.sigmaFlat; exact hc1
  have hc2' : (T'.bg (k + 1) (T'.t (k + 1))).sigma κ ≤
      T'.gaugeJ Cg (k + 1) * T'.sigmaFlat (k + 1) := by
    unfold Background.sigma TowerData.sigmaFlat; exact hc2
  exact hR1 T' (k + 1) (T'.t (k + 1)) (T'.t (k + 1)) R K (by omega) hβpos hβle hNrow hNprev
      ⟨htIn_le, le_rfl⟩ hramp hK hS4 hGK hGl hAmp hP hθL huL homL
    hOm hc1' hc2'

/-- The child of the selected run is built: its recipe records, its jets and its birth record with
the growth monotone and `whatD` positive until it vanishes at parking, with `exp Λ` the parked
growth. -/
theorem theoremH_child {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hB : ∀ c, (run c).BaseOK)
    (cstar : ControlMember flatScheme)
    (hlam : ((run cstar).P (k + 1)).Λ =
      Real.log ((run cstar).growth (k + 1) ((run cstar).t (k + 1))))
    (hboot : (∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s) ∧
      (StagePDE Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageSizes Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageJets Cε (run cstar) k ((run cstar).t (k + 1)) ∧
        Abs10UpTo (k + 1) ((run cstar).epsJ Cε) (fun j ↦ (run cstar).psi0 j) ∧
        TowerEstimates.TowerData.ClassFacts (run cstar) k ((run cstar).t (k + 1)) ∧
        ∀ m, 1 ≤ m → m ≤ k → (run cstar).IntervalL m ((run cstar).tIn m) ((run cstar).t (k + 1))))
    (hW3 : (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ∈
      Icc (3.2 : ℝ) 5.7)
    (hgain : 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ)
    (CR' : ℝ) (hCR'pos : 0 < CR') (hCR'le : 2 * CR' ≤ ((run cstar).P (k + 1)).gauge (Cg βnext))
    (hH1 : (run cstar).H1m (k + 1) CR' ((run cstar).t (k + 1)))
    (hH2 : (run cstar).H2m (k + 1) ((run cstar).t (k + 1)))
    (hL : (run cstar).IntervalL (k + 1) (T.t k) ((run cstar).t (k + 1)))
    (hhab : ∃ tv : ℝ, T.t k < tv ∧ tv < (run cstar).t (k + 1) ∧
      ∀ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1) ((run cstar).t (k + 1))),
        (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R →
          Layer.Hab R ((run cstar).psi0 (k + 1)) ((1e4 / (run cstar).psi0 (k + 1)) ^ 2) tv
            ((run cstar).t (k + 1)) ((run cstar).t (k + 1)) ∧
          Layer.HabSel R tv ((run cstar).t (k + 1)))
    (hamp : ∀ u ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)),
      0 ≤ (run cstar).growth (k + 1) u ∧
      (run cstar).growth (k + 1) u * ((run cstar).P (k + 1)).thetaSeed ≤
      2 * ((run cstar).P (k + 1)).thetaPark)
    (hsc :
      3 ≤ Real.log ((run cstar).N (k + 1)) ∧
      (0 < (run cstar).psi0 (k + 1) ∧ (run cstar).psi0 (k + 1) ≤ 1 / 100) ∧
      (κ ≤ ((run cstar).P (k + 1)).gauge (Cg βnext) ∧
        (((run cstar).P (k + 1)).gauge (Cg βnext))⁻¹ ≤ κ) ∧
      ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).Aflat ≤
        ((run cstar).P (k + 1)).gauge (Cg βnext) ∧
      (1 ≤ (run cstar).N k ∧ (run cstar).N k ≤ ((run cstar).P (k + 1)).gauge (Cg βnext)) ∧
      ((run cstar).P (k + 1)).gammaStar ≤ Real.log ((run cstar).N (k + 1)) ^ (8 / βnext + 4) ∧
      (run cstar).t (k + 1) - T.t k ≤ 2 * Real.log ((run cstar).N (k + 1)) ∧
      (0 < ((run cstar).P (k + 1)).gammaStar * ((run cstar).P (k + 1)).ell ∧
        ((run cstar).P (k + 1)).gammaStar * ((run cstar).P (k + 1)).ell ≤ 1) ∧
      (((run cstar).N k)⁻¹ ≤ 2 / ((run cstar).bg (k + 1) ((run cstar).t (k + 1))).sigma κ ∧
        T.t k + ((run cstar).N k)⁻¹ ≤ (run cstar).manStart (k + 1)) ∧
      (Real.exp 1 ≤ (run cstar).N k ∧
        (run cstar).N k ≤ (Real.log ((run cstar).N (k + 1)) / (2 * βnext)) ^
          (4 / ((run cstar).P k).β) ∧
        (run cstar).N k ^ 2 ≤ (run cstar).N (k + 1)) ∧
      NStar βnext ≤ (run cstar).N (k + 1)) :
    0 < (run cstar).growth (k + 1) ((run cstar).t (k + 1)) ∧
    0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ ∧
    NStar βnext ≤ (run cstar).N (k + 1) ∧
    (run cstar).ChildBuiltAt Cg (k + 1) ∧
    (∀ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1) ((run cstar).t (k + 1))),
      (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R →
      Layer.AmpBound ((run cstar).P (k + 1)) R) ∧
    SiteJetBounds (run cstar) ((run cstar).epsJ Cε) (k + 1) ((run cstar).t (k + 1)) ∧
    (∃ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1) ((run cstar).t (k + 1))),
      (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R ∧
      (∀ t' ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)),
        0 ≤ R.growth t' ∧ R.growth t' * ((run cstar).P (k + 1)).thetaSeed ≤
          2 * ((run cstar).P (k + 1)).thetaPark) ∧
      ∃ K : S4Const, S4Hyp R ((run cstar).P (k + 1)) K ∧
        GaugeHyp κ ((run cstar).P (k + 1)) ((run cstar).bg (k + 1) ((run cstar).t (k + 1))) K
          ((run cstar).N k) (Cg ((run cstar).P (k + 1)).β) ∧
        Layer.S4GlobalHyp ((run cstar).bg (k + 1) ((run cstar).t (k + 1)))
          ((run cstar).P (k + 1)) K) ∧
    (∃ C : ℝ, 0 < C ∧ 2 * C ≤ ((run cstar).P (k + 1)).gauge (Cg ((run cstar).P (k + 1)).β) ∧
      (run cstar).H1m (k + 1) C ((run cstar).t (k + 1))) ∧
    (∃ tv : ℝ, (run cstar).tIn (k + 1) < tv ∧ tv < (run cstar).t (k + 1) ∧
      (∀ t' ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).tIn (k + 1) +
        ((run cstar).N ((k + 1) - 1))⁻¹),
        ‖(run cstar).Rhat (k + 1) t' ((run cstar).tIn (k + 1))‖ ≤ Real.exp 3) ∧
      MonotoneOn ((run cstar).growth (k + 1)) (Icc tv ((run cstar).t (k + 1))) ∧
      (∀ t' ∈ Ico tv ((run cstar).t (k + 1)), 0 < (run cstar).whatD (k + 1) t') ∧
      (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 ∧ Real.exp ((run cstar).P (k + 1)).Λ =
        (run cstar).growth (k + 1) ((run cstar).t (k + 1))) := by
  set T' := run cstar
  set ts := T'.t (k + 1)
  have hκ : 0 < κ := hD.kpos
  have hk : 1 ≤ k := hD.hk
  have hP : PotentialTheoryR2 := hD.pot
  have hSR : T.StateRed k := hD.state.1
  have hrunc := hrun cstar
  have hB' : T'.BaseOK := hB cstar
  have hA : T.AgreesUpTo T' k := hrunc.agrees
  have hβ : (T'.P (k + 1)).β = βnext := hrunc.beta
  have hβpos : 0 < (T'.P (k + 1)).β := (T'.P (k + 1)).β_pos
  have hβle : (T'.P (k + 1)).β ≤ 1 / 80 := (T'.P (k + 1)).β_le
  have htk' : T'.t k = T.t k := (hA.times k le_rfl).1
  have htIn : T'.tIn (k + 1) = T.t k := by
    change T'.t (k + 1 - 1) = _; rw [show k + 1 - 1 = k from rfl, htk']
  have hkk : (k + 1) - 1 = k := rfl
  have hN1eq : T'.N (k + 1) = (T'.P (k + 1)).N := by simp [TowerData.N]
  obtain ⟨htkms, hmsts⟩ := hrunc.tD_gt
  have htk_lt : T.t k < ts := htkms.trans hmsts
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono.monotoneOn (show 0 ≤
      k from Nat.zero_le _) (show k ≤ k from le_rfl) (Nat.zero_le _)
  obtain ⟨hL3, ⟨hψpos, hψle⟩, ⟨hκg, hgκ⟩, hAfg, ⟨hNk1', hNkg⟩, hγg, hera, hℓ,
      ⟨hburn, hrampms⟩, hgk, hNthr⟩ := hsc
  obtain ⟨Ct, hCtall, hTR⟩ := hD.taylor
  have hCt : 0 ≤ Ct (T'.P (k + 1)).β ∧ Tower.CgLower Ct (T'.P (k + 1)).β ≤ Cg (T'.P (k + 1)).β :=
    hCtall _ hβpos hβle
  have hCg0 : 0 ≤ Cg (T'.P (k + 1)).β := by
    have h := hD.cg _ hβpos hβle; have : 0 ≤ 8 / (T'.P (k + 1)).β := by positivity
    linarith
  have hpr : IsPartialRun T T' k cstar βnext ts :=
    isPartialRun_of_isStageRun T T' k cstar βnext hrunc ht0 ts ⟨htk_lt.le, le_rfl⟩
  obtain ⟨hwf, hAf1⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD cstar T' ts hpr ts
      ⟨htk_lt, le_rfl⟩
    (fun s hs ↦ (hboot.1 s hs).2.2.1)
  have hgauge : (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) =
      Real.log (T'.N (k + 1)) ^ Cg (T'.P (k + 1)).β := by
    rfl
  have hgβ : (T'.P (k + 1)).gauge (Cg βnext) =
      (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) := by rw [hβ]
  have hL1 : 1 ≤ Real.log (T'.N (k + 1)) := by linarith
  have hg1 : 1 ≤ (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) := by
    rw [hgauge]; exact Real.one_le_rpow hL1 hCg0
  have hγg' : (T'.P (k + 1)).gammaStar ≤ Real.log (T'.N (k + 1)) ^ (8 / (T'.P (k + 1)).β + 4) := by
    rw [hβ]; exact hγg
  set K₀ : S4Const := ⟨CR', 1, 1, 1, hCR'pos, le_rfl, one_pos, one_pos⟩
  have hG₀ : GaugeHyp κ (T'.P (k + 1)) (T'.bg (k + 1) ts) K₀ (T'.N k) (Cg (T'.P (k + 1)).β) := by
    refine
      { N_ge := ?_, psi0_le := by
                      show (T'.P (k + 1)).psi0 ≤ 0.01
                      exact le_trans hψle (by norm_num), CR' := ?_, P := hg1, Tera := hg1,
        CX := hg1, gammaStar := ?_, psi0_pos := hψpos, Aflat := ⟨hAf1, by rw [← hgβ]; exact hAfg⟩,
        kappa := ⟨hκ, by rw [← hgβ]; exact hκg, by rw [← hgβ]; exact hgκ⟩, Nprev :=
          ⟨hNk1', by rw [← hgβ]; exact hNkg⟩ }
    · rw [← hN1eq]
      have h3 : Real.exp 1 ≤ Real.exp (Real.log (T'.N (k + 1))) := Real.exp_le_exp.2 (by linarith)
      rwa [Real.exp_log (by rw [hN1eq]; exact Real.exp_pos _)] at h3
    · change CR' ≤ _; rw [← hgβ]; linarith
    · rw [hgauge]
      exact hγg'.trans (Real.rpow_le_rpow_of_exponent_le hL1 (hD.cg _ hβpos hβle))
  have hγbound : (T'.P (k + 1)).gammaStar ≤
      Real.log (T'.P (k + 1)).N ^ (8 / (T'.P (k + 1)).β + 4) := by
    grind
  have hCR'le' : CR' ≤ (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) := by rw [← hgβ]; linarith
  obtain ⟨K, hKCR, hKP, hKT, hKCX, hGK⟩ :=
    chain_pde_layer_gauge Cg Ct (T'.P (k + 1)) hβpos (T'.bg (k + 1) ts) (T'.bg (k + 1) ts)
    K₀ (T'.N k) hG₀ rfl hCt CR' hCR'pos hCR'le' (by rw [← hN1eq]; exact hL3) hγbound
  obtain ⟨-, -, -, -, hcls, -⟩ := hboot.2
  have hsteer : ∀ u ∈ Icc (T.t k) ts, |deriv T'.ψ u| ≤ 1 :=
    fun u hu ↦ hcls.steerRate u (by rw [htk']; exact hu)
  have hOm0 : ∀ u ∈ Icc (T.t k) ts, |T'.Om0 u| ≤ 3.3 * Real.sqrt (κ * T'.base.A0) :=
    theoremH_child_aux_Om0 Cg Cε T T' k hk hA hSR hboot.1
  have hNrow : Nrow βnext ≤ T'.N (k + 1) := (hD.nrow βnext (by rw [← hβ]; exact hβpos)).trans hNthr
  obtain ⟨hrowsCg, hrowsCt, hglob⟩ :=
    theoremH_child_aux_rows NStar Cg Cε Nrow Kexp T k βnext hD cstar T' ts hpr hB' ts
        ⟨htk_lt, le_rfl⟩
    hboot.2.1 hboot.2.2.1 hsteer hOm0 hNrow hgk Ct hTR
  have hglobK : Layer.S4GlobalHyp (T'.bg (k + 1) ts) (T'.P (k + 1)) K :=
    hglob K (by rw [hKP, hN1eq])
  obtain ⟨R, hK⟩ := hrunc.kin (k + 1) (by omega) le_rfl
  obtain ⟨tv, htv1, htv2, hhabR⟩ := hhab
  have hgr : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      ∀ s ∈ Icc (T'.tIn (k + 1)) ts, R'.growth s = T'.growth (k + 1) s ∧
      R'.whatD s = T'.whatD (k + 1) s ∧
        R'.Rhat s (T'.tIn (k + 1)) = T'.Rhat (k + 1) s (T'.tIn (k + 1)) := by
    intro R' hK' s hs
    have h := hK'.Rhat_eq (T'.tIn (k + 1)) ⟨le_rfl, hs.1.trans hs.2⟩ s hs
    exact ⟨by change R'.Rhat s (T'.tIn (k + 1)) (e 0) 0 =
          T'.Rhat (k + 1) s (T'.tIn (k + 1)) (e 0) 0; rw [h],
      by change R'.Rhat s (T'.tIn (k + 1)) (e 0) 1 =
          T'.Rhat (k + 1) s (T'.tIn (k + 1)) (e 0) 1; rw [h], h⟩
  have htIn_le : T'.tIn (k + 1) ≤ ts := by rw [htIn]; exact htk_lt.le
  have hampOf : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      Layer.AmpBound (T'.P (k + 1)) R' := by
    intro R' hK' t ht
    rw [(hgr R' hK' t ht).1]; exact hamp t ht
  have hburn2 : (T'.N k)⁻¹ ≤ 2 / (T'.bg (k + 1) ts).sigma κ := hburn
  have hrampOf : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      ∀ t ∈ Icc (T'.bg (k + 1) ts).tIn (T'.bg (k + 1) ts).τ, t ≤ (T'.bg (k + 1) ts).tIn +
        (T'.N ((k + 1) - 1))⁻¹ →
        ‖R'.Rhat t (T'.bg (k + 1) ts).tIn‖ ≤ Real.exp 3 := by
    intro R' hK' t ht htr
    have ht' : t ∈ Icc (T'.tIn (k + 1)) ts := ht
    rw [hkk] at htr
    exact Layer.norm_rhat_le_burnin R' _ _ _ _ _ (hhabR R' hK').1 _ t le_rfl ht'.1
      (htr.trans
        (by have := hburn2; change T'.tIn (k + 1) + (T'.N k)⁻¹ ≤
             T'.tIn (k + 1) + 2 / (T'.bg (k + 1) ts).sigma κ; linarith)) ht'.2
  have hselOf : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      Layer.HabSel R' tv ts :=
    fun R' hK' ↦ (hhabR R' hK').2
  have hgpos : 0 < T'.growth (k + 1) ts := by
    have h := (hhabR R hK).1.growth_pos ts ⟨htIn_le, le_rfl⟩
    rwa [(hgr R hK ts ⟨htIn_le, le_rfl⟩).1] at h
  have hΛ : Real.exp (T'.P (k + 1)).Λ = T'.growth (k + 1) ts := by rw [hlam, Real.exp_log hgpos]
  have hΛOf : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      Layer.ReadsOffLambda (T'.P (k + 1)) R' (T'.t (k + 1)) := by
    intro R' hK'
    change Real.exp (T'.P (k + 1)).Λ = R'.growth (T'.t (k + 1))
    rw [(hgr R' hK' ts ⟨htIn_le, le_rfl⟩).1]; exact hΛ
  have hγ1 : 1 ≤ (T'.P (k + 1)).gammaStar := by
    have hψ' : 0 < (T'.P (k + 1)).psi0 := hψpos
    have : (T'.P (k + 1)).psi0 ≤ 1 / 100 := hψle
    unfold LayerParams.gammaStar; rw [le_div_iff₀ hψ']; linarith
  have hH1K : T'.H1m (k + 1) K.CR' ts := by rw [hKCR]; exact hH1
  have hera' : ts - T'.tIn (k + 1) ≤ 2 * Real.log (T'.N (k + 1)) := by rw [htIn]; exact hera
  have hS4of : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      S4Hyp R' (T'.P (k + 1)) K :=
    fun R' hK' ↦ chain_pde_layer_s4hyp Cg Ct T' (k + 1) (by omega) ts R' hK' hwf K
      (by rw [hKP, hN1eq]) (by rw [hKT, hN1eq])
      (by rw [hKCX, hN1eq]) hCt.1 hL3 hera' hγ1 hℓ hH1K hH2 hrowsCg hrowsCt
  have hthr1 : Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T'.P (k + 1)).β ≤ T'.N (k + 1) := by
    rw [hβ]; exact (hD.ndom βnext (by rw [← hβ]; exact hβpos)).trans hNthr
  obtain ⟨hthr4, -⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T'.P (k + 1)).β (T'.N (k + 1))
      hβpos hCg0 hthr1
  have hspec := Tower.thr4_spec Pr Cg Kexp (T'.P (k + 1)).β
  have hN49 :
      Classical.choose (Layer.exists_stageOutput Pr (T'.P (k + 1)).β (Cg (T'.P (k + 1)).β)) ≤
      (T'.P (k + 1)).N := by
    linarith
  have hrampEnd : (T'.bg (k + 1) ts).tIn + (T'.N ((k + 1) - 1))⁻¹ ≤ T'.t (k + 1) := by
    change T'.tIn (k + 1) + (T'.N ((k + 1) - 1))⁻¹ ≤ T'.t (k + 1)
    rw [hkk, htIn]; exact hrampms.trans hmsts.le
  have hsizes : ∀ R' : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) ts), T'.IsKinOn (k + 1) ts R' →
      ∃ tv' : ℝ, Layer.StageOutput Pr (T'.P (k + 1)) (T'.bg (k + 1) ts) R' (T'.N ((k + 1) - 1))
        tv' (T'.t (k + 1))
        (CszOf Pr (T'.P (k + 1)).β (Cg (T'.P (k + 1)).β))
          (CshOf Pr (T'.P (k + 1)).β (Cg (T'.P (k + 1)).β)) := by
    intro R' hK'
    have hburn' : (T'.N ((k + 1) - 1))⁻¹ ≤ 2 / (T'.bg (k + 1) ts).sigma κ := by
      rw [hkk]; exact hburn2
    exact ⟨tv, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Layer.exists_stageOutput Pr (T'.P (k + 1)).β (Cg (T'.P (k + 1)).β)))) (T'.P (k +
        1)) rfl hN49 R' K (T'.N ((k + 1) - 1)) tv (T'.t (k + 1))
      (by rw [hkk]; exact hGK) (hS4of R' hK') hglobK (hampOf R' hK') hP (hrampOf R' hK')
        (hselOf R' hK') (hΛOf R' hK') hburn' hrampEnd⟩
  have hjets : SiteJetBounds T' (T'.epsJ Cε) (k + 1) ts :=
    theoremH_child_aux_jets hκ Cg Cε Nrow hD.rows.2 hP T' k (by rw [hβ]; exact hNrow) (by linarith)
      R K hK (hS4of R hK) hGK hglobK
      (hampOf R hK) (hrunc.realised (k + 1) (by omega) le_rfl R hK) htIn hL hlam hgpos hW3.1
      hψle (by rw [htIn]; exact hrampms.trans hmsts.le) htk_lt
  refine ⟨hgpos, hgain, hNthr, fun R' hK' ↦ hsizes R' hK', hampOf, hjets, ?_, ?_, ?_⟩
  · refine ⟨R, hK, fun t' ht' ↦ ?_, K, hS4of R hK, hGK, hglobK⟩
    rw [(hgr R hK t' ht').1]; exact hamp t' ht'
  · exact ⟨CR', hCR'pos, by rw [← hgβ]; exact hCR'le, hH1⟩
  · refine ⟨tv, by rw [htIn]; exact htv1, htv2, ?_, ?_, ?_, (hselOf R hK).parks ▸ ?_, hΛ⟩
    · intro t' ht'
      have ht'e : t' ∈ Icc (T'.tIn (k + 1)) ts :=
        ⟨ht'.1, ht'.2.trans (by rw [hkk, htIn]; exact hrampms.trans hmsts.le)⟩
      rw [← (hgr R hK t' ht'e).2.2]
      exact hrampOf R hK t' ht'e ht'.2
    · intro a ha b hb hab
      have hsub : Icc tv ts ⊆ Icc (T'.tIn (k + 1)) ts :=
        Icc_subset_Icc (by rw [htIn]; exact htv1.le) le_rfl
      rw [← (hgr R hK a (hsub ha)).1, ← (hgr R hK b (hsub hb)).1]
      exact (hselOf R hK).mono ha hb hab
    · intro t' ht'
      have hsub : Icc tv ts ⊆ Icc (T'.tIn (k + 1)) ts :=
        Icc_subset_Icc (by rw [htIn]; exact htv1.le) le_rfl
      rw [← (hgr R hK t' (hsub (Ico_subset_Icc_self ht'))).2.1]; exact (hselOf R hK).pos t' ht'
    · rw [← (hgr R hK ts ⟨htIn_le, le_rfl⟩).2.1]

end Tower
end BoussinesqBlowup
