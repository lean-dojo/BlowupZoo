/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Angles
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.PropagatorBound
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.ChainStep.ClosedHalf

/-!
# The open half of the bootstrap step and the child records

The records up to `ts`, the class facts and the carried facts at `ts` give the carried facts on
`[ts, ts + ε)` for some `ε > 0` (`chain_open`). The records of the child layer follow: by
continuity induction its Jacobian stays at most `10 / psi0 (k + 1)` up to `ts`
(`child_records_aux_deform`), which gives its bounds `H2m` and its layer bounds (`child_records`).
`StageCarried` and the closed half `chain_closed` are in
`BoussinesqBlowup.StageStep.NextStage.ChainStep.ClosedHalf`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Under the inputs of Theorem R, the angle `delta m` at `ts` is at most its earlier values plus
`2.3e-6 psi0 (m + 1)`. -/
private theorem chain_open_aux_dmono {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme}
    {βnext ts : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ}
    (H : TowerEstimates.TowerData.RInputs T T' k c βnext ts Cg Cε C)
    (m : ℕ) (hm : m + 1 ≤ k) :
    ∀ v ∈ Icc (T'.t (m + 1)) ts, T'.delta m ts ≤ T'.delta m v + 2.3e-6 * T'.psi0 (m + 1) := by
  obtain ⟨-, _, _, -⟩ := H.prelim_aux_times
  have hψm := H.durations.2.2.2.2.1 (m + 1) (by omega) hm
  obtain ⟨-, hKc0, hc00, -, hcera, hKera⟩ := H.angles_aux_budget m hm
  obtain ⟨hcont, -⟩ := H.angles_aux_cont m hm
  have hrow := H.angles_aux_row m hm
  have hder := H.angles_aux_rate m hm
  have hexpK : Real.exp 4.5e-8 ≤ 1 + 1e-7 := by cega
  intro v hv
  have hsub : Icc v ts ⊆ Icc (T'.t (m + 1)) ts := Icc_subset_Icc_left hv.1
  obtain ⟨hup, -⟩ := TowerEstimates.scalar_comparison (T'.delta m) v ts (hcont.mono hsub)
    (fun s hs ↦ by
      obtain ⟨r, hd, -, -⟩ := hder s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩
      exact hd.differentiableAt)
  have h := hup _ _ hKc0 hc00 (fun w hw ↦ (hrow w (hsub hw)).2.2.1.le) (fun s hs ↦ by
      obtain ⟨r, hd, hhi, -⟩ := hder s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩
      rw [hd.deriv]; exact hhi) ts ⟨hv.2, le_rfl⟩
  have huv : ts - v ≤ ts - T'.t (m + 1) := by linarith [hv.1]
  have h1 := (mul_le_mul_of_nonneg_left huv hc00).trans hcera
  have h2 := (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left huv hKc0).trans hKera)).trans hexpK
  obtain ⟨-, hcapv, hposv, -⟩ := hrow v ⟨hv.1, hv.2⟩
  refine h.trans ?_
  calc _ ≤ (T'.delta m v + 2.2e-6 * T'.psi0 (m + 1)) * (1 + 1e-7) :=
        mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith [hψm.1])
    _ ≤ T'.delta m v + 2.3e-6 * T'.psi0 (m + 1) := by linarith [hψm.1]

/-- Near `ts` the propagators of each built layer move by less than `1.2` and `1.01` and its growth
and amplitude stay within the margins of the carried facts. -/
private theorem chain_open_aux_layer {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme}
    {βnext ts : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ}
    (H : TowerEstimates.TowerData.RInputs T T' k c βnext ts Cg Cε C) {t₁ : ℝ}
    (m : ℕ) (hm : m ≤ k)
    (hAc : ContinuousWithinAt (fun u ↦ T'.Agrad m u / T'.Aflat m) (Icc ts t₁) ts)
    (hclc : ContinuousWithinAt (T'.clock m) (Icc ts t₁) ts)
    (hτc : m + 1 ≤ k → ContinuousWithinAt (T'.tauTilt m) (Icc ts t₁) ts)
    (hδc : ∀ j, j + 1 ≤ k → ContinuousWithinAt (T'.delta j) (Icc ts t₁) ts)
    (hxic : ContinuousWithinAt (fun u ↦ ‖T'.xi m u‖) (Icc ts t₁) ts)
    (hpc : 1 ≤ m → ContinuousWithinAt (fun u ↦ ‖T'.Phi m u ts‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.Phi m ts u‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.Rhat m u ts‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (fun u ↦ ‖T'.Rhat m ts u‖) (Icc ts t₁) ts ∧
      ContinuousWithinAt (T'.growth m) (Icc ts t₁) ts)
    (hid : 1 ≤ m → T'.Phi m ts ts = 1 ∧ T'.Rhat m ts ts = 1 ∧ 0 < T'.growth m ts) :
    ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      (Real.exp (-(1e-6 : ℝ)) < T'.Agrad m u / T'.Aflat m ∧
        T'.Agrad m u / T'.Aflat m < Real.exp 0.123) ∧
      (m + 1 ≤ k → T'.clock m u < 2.467 ∧ 0.1538 * T'.psi0 (m + 1) < T'.delta m u ∧
        T'.delta m u < 0.312 * T'.psi0 (m + 1) ∧
        T'.delta m u < T'.delta m ts + 4e-5 * T'.psi0 (m + 1) ∧
        T'.delta m ts - 4e-5 * T'.psi0 (m + 1) < T'.delta m u ∧ 0 < T'.tauTilt m u ∧
        T'.tauTilt m u < 0.312 * T'.psi0 (m + 1)) ∧
      (m + 2 ≤ k → 0.49 * T'.rho (m + 1) ^ (1 / 3 : ℝ) < T'.delta m u / T'.delta (m + 1) u) ∧
      (1 ≤ m → T'.N m < ‖T'.xi m u‖ ∧ ‖T'.xi m u‖ < 6.5 * T'.N m / T'.psi0 m ∧
        ‖T'.Phi m u ts‖ < 1.2 ∧ ‖T'.Phi m ts u‖ < 1.2 ∧ ‖T'.Rhat m u ts‖ < 1.01 ∧
        ‖T'.Rhat m ts u‖ < 1.01 ∧
        T'.growth m u < 1.01 * T'.growth m ts ∧ T'.growth m ts < 1.01 * T'.growth m u ∧
        Real.exp (-2e-8) < T'.Theta m u / T'.Theta m (T'.t m) ∧ T'.Theta m u / T'.Theta m (T'.t m) <
          Real.exp 2e-8) := by
  have hSR := H.state.1
  obtain ⟨-, hle, htk, -⟩ := H.prelim_aux_times
  obtain ⟨hang, -⟩ := H.angles
  have hψ := H.durations.2.2.2.2.1
  have htsI : ts ∈ Icc (T'.t k) ts := ⟨htk, le_rfl⟩
  have htm : T'.t m ≤ ts := (hle m k hm le_rfl).trans htk
  have hNm : 0 < T'.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T' m
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
  obtain ⟨hglo, hghi, -⟩ := (H.orr m hm).1 ts htsI
  have eg1 := chain_open_aux_monotone_aux_gt hAc
    (lt_of_lt_of_le (Real.exp_lt_exp.2 (by norm_num)) hglo : Real.exp (-(1e-6 : ℝ)) < _)
  have eg2 := chain_open_aux_monotone_aux_lt hAc
    (lt_of_le_of_lt hghi (Real.exp_lt_exp.2 (by norm_num)) : _ < Real.exp 0.123)
  have eab : ∀ᶠ u in 𝓝[Icc ts t₁] ts, m + 1 ≤ k → T'.clock m u < 2.467 ∧
      0.1538 * T'.psi0 (m + 1) < T'.delta m u ∧ T'.delta m u < 0.312 * T'.psi0 (m + 1) ∧
      T'.delta m u < T'.delta m ts + 4e-5 * T'.psi0 (m + 1) ∧
      T'.delta m ts - 4e-5 * T'.psi0 (m + 1) < T'.delta m u ∧ 0 < T'.tauTilt m u ∧
      T'.tauTilt m u < 0.312 * T'.psi0 (m + 1) := by
    by_cases hm1 : m + 1 ≤ k
    · have hψm := hψ (m + 1) (by omega) hm1
      have hτc' := hτc hm1
      have hδc' := hδc m hm1
      obtain ⟨-, -, -, hchi, -⟩ := H.torque m hm1 ts htsI
      obtain ⟨hδlo, hδhi, -, -, hτ0, hτhi, -⟩ := hang m hm1 ts htsI
      have hh := mul_le_mul_of_nonneg_right hexplo hψm.1.le
      have a1 := chain_open_aux_monotone_aux_lt hclc (show T'.clock m ts < 2.467 by linarith)
      have a2 := chain_open_aux_monotone_aux_gt hδc' (show 0.1538 * T'.psi0 (m + 1) <
          T'.delta m ts by linarith)
      have a3 := chain_open_aux_monotone_aux_lt hδc' (show T'.delta m ts <
          0.312 * T'.psi0 (m + 1) by linarith)
      have a4 := chain_open_aux_monotone_aux_lt hδc'
        (show T'.delta m ts < T'.delta m ts + 4e-5 * T'.psi0 (m + 1) by linarith)
      have a5 := chain_open_aux_monotone_aux_gt hδc'
        (show T'.delta m ts - 4e-5 * T'.psi0 (m + 1) < T'.delta m ts by linarith)
      have a6 := chain_open_aux_monotone_aux_gt hτc' hτ0
      have a7 := chain_open_aux_monotone_aux_lt hτc' (show T'.tauTilt m ts <
          0.312 * T'.psi0 (m + 1) by linarith)
      filter_upwards [a1, a2, a3, a4, a5, a6, a7] with u h1 h2 h3 h4 h5 h6 h7 _
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h hm1
  have erat : ∀ᶠ u in 𝓝[Icc ts t₁] ts,
      m + 2 ≤ k → 0.49 * T'.rho (m + 1) ^ (1 / 3 : ℝ) < T'.delta m u / T'.delta (m + 1) u := by
    by_cases hm2 : m + 2 ≤ k
    · have hδm := hδc m (by omega)
      have hδm' := hδc (m + 1) (by omega)
      obtain ⟨-, -, hpos', -, -, -, -⟩ := hang (m + 1) (by omega) ts htsI
      obtain ⟨-, -, -, -, -, -, hrat⟩ := hang m (by omega) ts htsI
      have hρ : 0 < T'.rho (m + 1) ^ (1 / 3 : ℝ) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
          (hSR.S7_rho (m + 1) (by omega) (by omega))) _
      have hqc : ContinuousWithinAt (fun u ↦ T'.delta m u / T'.delta (m + 1) u) (Icc ts t₁) ts :=
        hδm.div hδm' hpos'.ne'
      have hv := hrat hm2
      have a1 := chain_open_aux_monotone_aux_gt hqc
        (show 0.49 * T'.rho (m + 1) ^ (1 / 3 : ℝ) < T'.delta m ts / T'.delta (m + 1) ts by linarith)
      filter_upwards [a1] with u h1 _
      exact h1
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h hm2
  have erec : ∀ᶠ u in 𝓝[Icc ts t₁] ts, 1 ≤ m → T'.N m < ‖T'.xi m u‖ ∧
      ‖T'.xi m u‖ < 6.5 * T'.N m / T'.psi0 m ∧
      ‖T'.Phi m u ts‖ < 1.2 ∧ ‖T'.Phi m ts u‖ < 1.2 ∧ ‖T'.Rhat m u ts‖ < 1.01 ∧
      ‖T'.Rhat m ts u‖ < 1.01 ∧
      T'.growth m u < 1.01 * T'.growth m ts ∧ T'.growth m ts < 1.01 * T'.growth m u ∧
      Real.exp (-2e-8) < T'.Theta m u / T'.Theta m (T'.t m) ∧
      T'.Theta m u / T'.Theta m (T'.t m) < Real.exp 2e-8 := by
    by_cases h1 : 1 ≤ m
    · have hψm := hψ m h1 hm
      obtain ⟨hΦ1, hΦ2, hR1, hR2, hGc⟩ := hpc h1
      obtain ⟨hΦid, hRid, hG0⟩ := hid h1
      have hxlo : T'.N m < ‖T'.xi m ts‖ := by
        obtain ⟨hlo, -⟩ := (H.orr m hm).2 (T'.t m) ⟨le_rfl, htm⟩ ts ⟨htm, le_rfl⟩
        have hW := hSR.W3_stretch m h1 hm
        have hpark : ‖T'.xi m (T'.t m)‖ = T'.N m * ‖T'.xiN m (T'.t m)‖ := by
          simp only [TowerData.xi, norm_smul, Real.norm_of_nonneg hNm.le]
        have he2 : (0.999 : ℝ) ≤ (Real.exp 1e-6)⁻¹ := by cega
        have h3 : 3.2 * T'.N m / T'.psi0 m ≤ ‖T'.xi m (T'.t m)‖ := by
          rw [hpark, div_le_iff₀ hψm.1]; nlinarith [hW.1]
        have h4 : (463 : ℝ) * T'.N m ≤ 3.2 * T'.N m / T'.psi0 m := by
          rw [le_div_iff₀ hψm.1]; nlinarith [hψm.2]
        have h5 : (Real.exp 1e-6)⁻¹ * ‖T'.xi m (T'.t m)‖ ≤ ‖T'.xi m ts‖ := by
          rw [inv_mul_le_iff₀ (Real.exp_pos _)]; exact hlo
        have h6 := mul_le_mul_of_nonneg_right he2 (norm_nonneg (T'.xi m (T'.t m)))
        linarith
      have hxhi : ‖T'.xi m ts‖ < 6.5 * T'.N m / T'.psi0 m := by
        have h := (H.strainH2 m h1 hm).2.2.2 ts htsI
        have : 6.46 * T'.N m / T'.psi0 m < 6.5 * T'.N m / T'.psi0 m :=
          div_lt_div_of_pos_right (by linarith) hψm.1
        linarith
      have b1 := chain_open_aux_monotone_aux_gt hxic hxlo
      have b2 := chain_open_aux_monotone_aux_lt hxic hxhi
      have hn1 : ‖T'.Phi m ts ts‖ < 1.2 := by rw [hΦid, norm_one]; norm_num
      have hn2 : ‖T'.Rhat m ts ts‖ < 1.01 := by rw [hRid, norm_one]; norm_num
      have b3 := chain_open_aux_monotone_aux_lt hΦ1 hn1
      have b4 := chain_open_aux_monotone_aux_lt hΦ2 hn1
      have b5 := chain_open_aux_monotone_aux_lt hR1 hn2
      have b6 := chain_open_aux_monotone_aux_lt hR2 hn2
      have b7 := chain_open_aux_monotone_aux_lt hGc (show T'.growth m ts <
          1.01 * T'.growth m ts by linarith)
      have b8 := chain_open_aux_monotone_aux_gt (continuousWithinAt_const.mul hGc)
        (show T'.growth m ts < 1.01 * T'.growth m ts by linarith)
      have hΘc : ContinuousWithinAt (fun u ↦ T'.Theta m u / T'.Theta m (T'.t m))
          (Icc ts t₁) ts := by
        have heq : T'.Theta m = fun s ↦
            TowerData.sgnAmp * (T'.ramp m s * (T'.P m).thetaSeed * T'.growth m s) := by
          funext s; simp [TowerData.Theta, show m ≠ 0 by omega]
        have hramp : Continuous (T'.ramp m) :=
          Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hΘ : ContinuousWithinAt (T'.Theta m) (Icc ts t₁) ts := by
          rw [heq]
          exact continuousWithinAt_const.mul
              ((hramp.continuousWithinAt.mul continuousWithinAt_const).mul hGc)
        exact hΘ.div_const _
      obtain ⟨hΘts, hflo, hfhi⟩ := H.feed m hm ts ⟨htm, le_rfl⟩
      obtain ⟨hΘtm, -, -⟩ := H.feed m hm (T'.t m) ⟨le_rfl, htm⟩
      have habs : |T'.Theta m ts| / |T'.Theta m (T'.t m)| =
          T'.Theta m ts / T'.Theta m (T'.t m) := by
        rw [abs_of_neg hΘts, abs_of_neg hΘtm, neg_div_neg_eq]
      rw [habs] at hflo hfhi
      have b9 := chain_open_aux_monotone_aux_gt hΘc
        (lt_of_lt_of_le (Real.exp_lt_exp.2 (by norm_num)) hflo : Real.exp (-2e-8) < _)
      have b10 := chain_open_aux_monotone_aux_lt hΘc
        (lt_of_le_of_lt hfhi (Real.exp_lt_exp.2 (by norm_num)) : _ < Real.exp 2e-8)
      filter_upwards [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10] with u c1 c2 c3 c4 c5
          c6 c7 c8 c9 c10 _
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
    · exact Filter.Eventually.of_forall fun u h ↦ absurd h h1
  filter_upwards [eg1, eg2, eab, erat, erec] with u h1 h2 h3 h4 h5
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

/-- The open half of the bootstrap step: records up to `ts`, the class facts and the carried facts
at `ts` give the carried facts on `[ts, ts + ε)` for some `ε > 0`. -/
theorem chain_open {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hclass : TowerEstimates.TowerData.ClassFacts T' k ts)
    (hcar : StageCarried Cg T T' k ts) :
    ∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cg T T' k s := by
  rcases eq_or_lt_of_le hts.2 with hEq | hlt1
  · refine ⟨1, one_pos, fun s hs hst ↦ ?_⟩
    have hsts : s = ts := le_antisymm (hEq ▸ hst) hs.1
    rw [hsts]; exact hcar
  obtain ⟨C, H, -⟩ := rinputs_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' ts
      hts hrec hclass
  have hκ : 0 < κ := H.prelim_aux_kpos
  have hk1 : 1 ≤ k := H.hk
  have hSR := H.state.1
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  obtain ⟨hA, -, -, -, -, -, -, -, -, hsmooth, -, hprop, -, -⟩ := id hrun
  have hdict := state_transport_aux_dict T T' k hA hD.state.1.hk hD.state.1.t_zero hD.state.1.t_mono
  have htk' : T'.t k = T.t k := ht k le_rfl
  have ht0 : 0 ≤ T.t k := by
    rw [← htk', ← hSR.t_zero]; exact hle 0 k (Nat.zero_le _) le_rfl
  have htk0 : 0 < T.t k := by
    rw [← htk', ← hSR.t_zero]; exact hlt 0 k (by omega) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ by
    change T'.t (m - 1) ≤ T.t k
    rw [← htk']; exact hle (m - 1) k (by omega) le_rfl
  have htinT : ∀ m, m ≤ k + 1 → T'.tIn m ≤ ts := fun m hm ↦ (htin m hm).trans hts.1
  obtain ⟨hang, hnz⟩ := H.angles
  have htsI : ts ∈ Icc (T'.t k) ts := ⟨htk, le_rfl⟩
  have hz : ∀ m, m ≤ k → T'.xiN m ts ≠ 0 := fun m hm ↦ (hnz m hm ts htsI).1
  have hzc : ∀ m, m ≤ k → T'.zc m ts ≠ 0 := by
    intro m hm h
    apply hz m hm
    unfold TowerData.zc at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Fin.isValue, Complex.zero_re, Complex.zero_im] at h0 h1
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hψ := H.durations.2.2.2.2.1
  have hslit : ∀ m, m + 1 ≤ k → T'.zc m ts * (starRingEnd ℂ) (T'.zc (m + 1) ts) ∈
      Complex.slitPlane ∧
      T'.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
    intro m hm
    obtain ⟨hψ0, hψ1⟩ := hψ (m + 1) (by omega) hm
    obtain ⟨-, hδhi, -, -, -, hτhi, -⟩ := hang m hm ts htsI
    constructor
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by rw [map_ne_zero]; exact hzc (m + 1) hm)⟩
      change T'.delta m ts ≠ Real.pi
      intro h; rw [h] at hδhi; nlinarith [Real.pi_gt_three]
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by simp)⟩
      change T'.tauTilt m ts ≠ Real.pi
      intro h; rw [h] at hτhi; nlinarith [Real.pi_gt_three]
  obtain ⟨hc1, hc2, hψc, hΦc, hGW, hRc⟩ :=
    chain_open_aux_continuity T k βnext c T' t₁ hrun ts hts hslit ht0 htin
  obtain ⟨hSC, -, hH1c, hH2c, hAmpc, hLenc⟩ := id hcar
  obtain ⟨-, hdrive, hpde, -, -⟩ := hrec ts ⟨hts.1, le_rfl⟩
  obtain ⟨-, hψS, hψr, -⟩ := TowerEstimates.TowerData.schedule_sizes T' k Cg H.state
  have hN : ∀ m, 0 < T'.N m := fun m ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T' m
  have hAflat : ∀ m, m ≤ k → 0 < T'.Aflat m := fun m hm ↦ hSR.Aflat_pos m hm
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
  have h8 : Real.exp 0.123 ≤ 8 := by cega
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hrt2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hcoc : ∀ m, 1 ≤ m → m ≤ k →
      ((∀ s ∈ Icc (T'.tIn m) t₁, T'.Phi m s s = 1) ∧
        ∀ r ∈ Icc (T'.tIn m) t₁, ∀ s ∈ Icc (T'.tIn m) t₁, ∀ t' ∈ Icc (T'.tIn m) t₁,
          (T'.Phi m t' s).comp (T'.Phi m s r) = T'.Phi m t' r) ∧
      ((∀ s ∈ Icc (T'.tIn m) t₁, T'.Rhat m s s = 1) ∧
        ∀ r ∈ Icc (T'.tIn m) t₁, ∀ s ∈ Icc (T'.tIn m) t₁, ∀ t' ∈ Icc (T'.tIn m) t₁,
          (T'.Rhat m t' s).comp (T'.Rhat m s r) = T'.Rhat m t' r) := by
    intro m h1 hm
    obtain ⟨-, -, hcl⟩ := hprop m h1 (by omega)
    exact ⟨chain_open_aux_cocycle fun s hs t' ht' ↦ ⟨(hcl s hs t' ht').1, (hcl s hs t' ht').2.1⟩,
      chain_open_aux_cocycle fun s hs t' ht' ↦ ⟨(hcl s hs t' ht').2.2.1, (hcl s hs t' ht').2.2.2⟩⟩
  have hGpos : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.growth m ts := by
    intro m h1 hm
    obtain ⟨⟨R, hK, -, K, hS4, -, -⟩, -⟩ := hpde m h1 hm
    have hA4 : 0 < T'.Aflat4 m := by
      have h1' := (H.bg_aflat_sigma_bounds m h1 hm).1
      nlinarith [hSR.Aflat_pos (m - 1) (by omega)]
    have htm : T'.t m ≤ ts := (hle m k hm le_rfl).trans htk
    have hsign := TowerEstimates.TowerData.theta_sign T' m ts (C m) (fun _ ↦ hA4)
        (fun _ ↦ ⟨R, hK, hS4.wf⟩)
      (fun _ ↦ H.H1own m h1 hm) (fun _ ↦ hSR.ramp_end m h1 hm) htm
      (fun u hu ↦ ((H.feed m hm u hu).1).ne)
    exact ((hsign ts ⟨htm, le_rfl⟩).2 h1).1
  have h212 : ∀ m, m + 1 ≤ k → 2.12 ≤ T'.clock m ts := fun m hm ↦ by
    obtain ⟨-, -, hl, -, -⟩ := H.torque m hm ts htsI
    exact (hSR.S2_land m (by omega)).1.trans hl
  have hB1 : (1 : ℝ) / 4 + ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j < 1 := by
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j ≤ 2 * (2 * T'.psi0Sched 1) := by
      obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j ↦ if 1 ≤ j ∧
          j ≤ k + 1 then 2 * T'.psi0Sched j else 0 := ⟨_, rfl⟩
      have ha0 : ∀ j, 1 ≤ j → 0 ≤ a j := fun j _ ↦ by
        by_cases hc : 1 ≤ j ∧ j ≤ k + 1
        · simp only [ha, hc, and_self, ite_true]; exact mul_nonneg (by norm_num)
              (hψS j hc.1 hc.2).1.le
        · simp only [ha, hc, ite_false]; exact le_rfl
      have har : ∀ j, 1 ≤ j → a (j + 1) ≤ (1 / 2) * a j := fun j hj ↦ by
        by_cases hc : j + 1 ≤ k + 1
        · have hc1 : (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := ⟨by omega, hc⟩
          have hc2 : (1 ≤ j ∧ j ≤ k + 1) := ⟨hj, by omega⟩
          simp only [ha, hc1, hc2, and_self, ite_true]
          have := hψr j hj (by omega)
          linarith [(hψS j hj (by omega)).1]
        · have hc1 : ¬ (1 ≤ j + 1 ∧ j + 1 ≤ k + 1) := fun h' ↦ hc h'.2
          have hz : a (j + 1) = 0 := by simp only [ha, hc1, ite_false]
          rw [hz]
          exact mul_nonneg (by norm_num) (ha0 j hj)
      have h := chain_closed_aux_geom a ha0 har (k + 1)
      have hre : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j = ∑ j ∈ Finset.Icc 1 (k + 1), a j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; simp [ha, hj.1, hj.2]
      rw [hre]
      refine h.trans ?_
      have ha1 : a 1 = 2 * T'.psi0Sched 1 := by simp [ha, show 1 ≤ k + 1 from by omega]
      have hak : 0 ≤ a (k + 1) := ha0 (k + 1) (by omega)
      simp only [Nat.succ_ne_zero, ite_false, mul_one]
      linarith
    have h1 := (hψS 1 le_rfl (by omega)).2
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j :=
    Finset.sum_nonneg fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact mul_nonneg (by norm_num) (hψS j hj.1 hj.2).1.le
  have hψts : |T'.ψ ts| < 1 / 4 := by
    have hsup := hSC.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩
    have hm1 : |T'.ψ ts| < 1 := hsup.trans_lt hB1
    have htilt0 : T'.tauTilt 0 ts = T'.ψ ts :=
      chain_closed_aux_base_tilt T' ts ⟨by linarith [(abs_lt.1 hm1).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 hm1).2, Real.pi_gt_three]⟩
    obtain ⟨-, -, -, -, hτ0, hτ0hi, -⟩ := hang 0 (by omega) ts htsI
    have hψ1 := hψ 1 le_rfl hk1
    rw [htilt0] at hτ0 hτ0hi
    rw [abs_of_pos hτ0]
    linarith [hψ1.1, hψ1.2]
  have cwa : ∀ {f : ℝ → ℝ} {a : ℝ}, ContinuousOn f (Icc a t₁) → a ≤ ts →
      ContinuousWithinAt f (Icc ts t₁) ts :=
    fun hf ha ↦ chain_open_aux_monotone_aux_cwa hf ha hts.2
  have E0 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, ∀ m, m + 1 ≤ k → T'.clock m ts ≤ T'.clock m u :=
    chain_open_aux_ev (chain_open_aux_monotone NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB'
      ts hts hrec hclass
      fun m hm ↦ (hang m hm ts htsI).2.2.2.2.1)
  have hσk1 : 0 < T.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hD.state.1.Aflat_pos (k - 1) (by omega)))
  have hσk : 0 < T.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hD.state.1.Aflat_pos k le_rfl))
  have hσk' : T'.sigmaFlat k = T.sigmaFlat k := (hdict.1 k le_rfl).2.2.2.2.2.2.2.1
  have E1 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |T'.ψ u| < 1 / 4 ∧ |deriv T'.ψ u| < 1 ∧
      (ts < T'.manStart (k + 1) → u < T'.manStart (k + 1) ∧
        u - T.t k < 1.09 / T.sigmaFlat (k - 1)) ∧
      -(1e-6 * T.sigmaFlat k) < T'.Omega k u ∧ T'.Omega k u < 3.3 * T.sigmaFlat k := by
    have e1 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |T'.ψ u| < 1 / 4 :=
      chain_open_aux_monotone_aux_lt
        (continuous_abs.continuousAt.comp_continuousWithinAt (cwa hψc hts.1)) hψts
    have e2 : ∀ᶠ u in 𝓝[Icc ts t₁] ts, |deriv T'.ψ u| < 1 := by
      have hdc : ContinuousOn (deriv T'.ψ) (Ioo 0 t₁) :=
        (hsmooth.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
      have hca : ContinuousWithinAt (fun u ↦ |deriv T'.ψ u|) (Icc ts t₁) ts :=
        continuous_abs.continuousAt.comp_continuousWithinAt
          ((hdc.continuousAt (Ioo_mem_nhds (htk0.trans_le hts.1) hlt1)).continuousWithinAt)
      have hv := hdrive.2.2.2.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩
      exact chain_open_aux_monotone_aux_lt hca (by linarith)
    have e3 : ∀ᶠ u in 𝓝[Icc ts t₁] ts,
        ts < T'.manStart (k + 1) → u < T'.manStart (k + 1) ∧
        u - T.t k < 1.09 / T.sigmaFlat (k - 1) := by
      by_cases hms : ts < T'.manStart (k + 1)
      · have hwin : ts - T.t k < 1.09 / T.sigmaFlat (k - 1) := by
          rcases eq_or_lt_of_le hts.1 with h0 | h0
          · rw [← h0, sub_self]; positivity
          · have hwf := (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
                hrun ts ⟨h0, hts.2⟩
              fun s hs ↦ (hrec s hs).2.2.1).1
            have hw := (chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
              (fun s hs ↦ ⟨(hrec s hs).1, (hrec s hs).2.2.1, (hrec s hs).2.2.2.2⟩) hwf).2.1
            rw [min_eq_left hms.le] at hw
            have : 0.96 / T.sigmaFlat (k - 1) < 1.09 / T.sigmaFlat (k - 1) :=
              div_lt_div_of_pos_right (by norm_num) hσk1
            linarith
        have a1 :=
          chain_open_aux_monotone_aux_lt (continuousWithinAt_id (s := Icc ts t₁) (x := ts)) hms
        have a2 := chain_open_aux_monotone_aux_lt
          ((continuousWithinAt_id (s := Icc ts t₁) (x := ts)).sub continuousWithinAt_const) hwin
        filter_upwards [a1, a2] with u hu1 hu2 _
        exact ⟨hu1, hu2⟩
      · exact Filter.Eventually.of_forall fun u h ↦ absurd h hms
    have hΩkc : ContinuousWithinAt (T'.Omega k) (Icc ts t₁) ts := cwa (hc1 k le_rfl).1 hts.1
    obtain ⟨hΩ0, hΩ3⟩ := hclass.leverClock ts ⟨htk, le_rfl⟩
    rw [hσk'] at hΩ3
    have e4 := chain_open_aux_monotone_aux_gt hΩkc (show -(1e-6 * T.sigmaFlat k) <
        T'.Omega k ts by linarith)
    have e5 := chain_open_aux_monotone_aux_lt hΩkc (show T'.Omega k ts <
        3.3 * T.sigmaFlat k by linarith)
    filter_upwards [e1, e2, e3, e4, e5] with u h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have E2 := chain_open_aux_monotone_aux_fin fun m (hmk : m < k + 1) ↦ by
    have hm : m ≤ k := by omega
    refine chain_open_aux_layer H (t₁ := t₁) m hm ((cwa (hc1 m hm).2.1 hts.1).div_const _)
      ((cwa (hc1 m hm).1 hts.1).div_const _) (fun hm1 ↦ (hc2 m hm1).1) (fun j hj ↦ (hc2 j hj).2)
      (cwa (hc1 m hm).2.2 hts.1) (fun h1 ↦ ?_) (fun h1 ↦ ?_)
    · have htsJ : ts ∈ Icc (T'.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
      obtain ⟨hΦ1, hΦ2⟩ := chain_closed_aux_slices (hΦc m h1 hm) (v := ts) htsJ
      obtain ⟨hR1, hR2⟩ := chain_closed_aux_slices (hRc m h1 hm) (v := ts) htsJ
      exact ⟨cwa hΦ1 htsJ.1, cwa hΦ2 htsJ.1, cwa hR1 htsJ.1, cwa hR2 htsJ.1,
          cwa (hGW m h1 (by omega)).1 hts.1⟩
    · have htsJ : ts ∈ Icc (T'.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
      obtain ⟨⟨hΦid, -⟩, ⟨hRid, -⟩⟩ := hcoc m h1 hm
      exact ⟨hΦid ts htsJ, hRid ts htsJ, hGpos m h1 hm⟩
  have hall := chain_open_aux_monotone_aux_Icc ((E0.and E1).and E2)
  apply chain_open_aux_monotone_aux_eps'
  filter_upwards [hall, self_mem_nhdsWithin] with s hs hsI
  have hsS : s ∈ Icc ts s := ⟨hsI.1, le_rfl⟩
  have hst1 : s ≤ t₁ := hsI.2
  have F0 : ∀ u ∈ Icc ts s, ∀ m, m + 1 ≤ k → T'.clock m ts ≤ T'.clock m u :=
    fun u hu ↦ (hs u hu).1.1
  have F2 := fun u (hu : u ∈ Icc ts s) m (hm : m ≤ k) ↦ (hs u hu).2 m (Nat.lt_succ_of_le hm)
  have hΦsq : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.tIn m) s, ∀ v ∈ Icc (T'.tIn m) s,
      ‖T'.Phi m u v‖ ≤ 10 / T'.psi0 m := by
    intro m h1 hm
    have hψm := hψ m h1 hm
    obtain ⟨⟨-, hco⟩, -⟩ := hcoc m h1 hm
    have hsub : Icc (T'.tIn m) s ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc_right hst1
    have hB0 : 0 ≤ 7.3 + 6.7 / T'.psi0 m :=
      add_nonneg (by norm_num) (div_nonneg (by norm_num) hψm.1.le)
    have hBM : 1.2 * (7.3 + 6.7 / T'.psi0 m) ≤ 10 / T'.psi0 m := by
      have h1 : (284 : ℝ) ≤ 1.96 / T'.psi0 m := by rw [le_div_iff₀ hψm.1]; linarith [hψm.2]
      have h2 : 1.2 * (7.3 + 6.7 / T'.psi0 m) = 8.76 + 8.04 / T'.psi0 m := by ring
      have h3 : 10 / T'.psi0 m = 8.04 / T'.psi0 m + 1.96 / T'.psi0 m := by ring
      rw [h2, h3]; linarith
    have hM : 1.44 ≤ 10 / T'.psi0 m := by
      rw [le_div_iff₀ hψm.1]; linarith [hψm.2]
    exact chain_open_aux_square (fun r hr s' hs' t' ht' ↦
        hco r (hsub hr) s' (hsub hs') t' (hsub ht'))
      ⟨htinT m (by omega), hsI.1⟩ (H.strainH2 m h1 hm).2.2.1 hB0 hBM hM
      fun u hu ↦ ⟨((F2 u hu m hm).2.2.2 h1).2.2.1.le, ((F2 u hu m hm).2.2.2 h1).2.2.2.1.le⟩
  have hcore : ∀ m, m + 1 ≤ k → T'.WindowsBcore m (T'.tIn m) ts →
      T'.WindowsBcore m (T'.tIn m) s := by
    intro m hm hW
    have hψm := hψ (m + 1) (by omega) hm
    have hmk : m ≤ k := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine chain_open_aux_split hW.clock fun u hu _ ↦ ⟨(h212 m hm).trans (F0 u hu m hm), ?_⟩
      exact ((F2 u hu m hmk).2.1 hm).1.le
    · refine chain_open_aux_split hW.angle fun u hu _ ↦ ?_
      obtain ⟨-, hlo, hhi, -⟩ := (F2 u hu m hmk).2.1 hm
      exact ⟨hlo.le, hhi.le⟩
    · refine chain_open_aux_split hW.angle_mono fun u hu v hv ↦ ?_
      obtain ⟨-, -, -, h4, -⟩ := (F2 u hu m hmk).2.1 hm
      rcases le_or_gt v ts with hv' | hv'
      · have hmono := chain_open_aux_dmono H m hm v ⟨hv.1, hv'⟩
        linarith [hψm.1]
      · obtain ⟨-, -, -, -, h5, -⟩ := (F2 v ⟨hv'.le, hv.2.trans hu.2⟩ m hmk).2.1 hm
        linarith [hψm.1]
    · refine chain_open_aux_split hW.grad fun u hu _ ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu m hmk).1
      exact ⟨hlo.le, hhi.le⟩
    · refine chain_open_aux_split hW.tilt fun u hu _ ↦ ?_
      exact ((F2 u hu m hmk).2.1 hm).2.2.2.2.2.2.le
    · intro h1 u hu v hv _
      exact hΦsq m h1 hmk u hu v hv
  have hLs : ∀ m, 1 ≤ m → m ≤ k → T'.IntervalL m (T'.tIn m) ts → T'.IntervalL m (T'.tIn m) s := by
    intro m h1 hm hL
    have hψm := hψ m h1 hm
    have hAf := hAflat m hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine chain_open_aux_split hL.A_window fun u hu _ ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu m hm).1
      rw [lt_div_iff₀ hAf] at hlo
      rw [div_lt_iff₀ hAf] at hhi
      have k1 := mul_le_mul_of_nonneg_right hhalf hAf.le
      have k2 := mul_le_mul_of_nonneg_right h8 hAf.le
      constructor
      · linarith
      · linarith
    · refine chain_open_aux_split hL.Omega_le fun u hu _ ↦ ?_
      rcases Nat.lt_or_ge m k with hmk | hmk
      · obtain ⟨hcl, -⟩ := (F2 u hu m hm).2.1 hmk
        have hclo := (h212 m hmk).trans (F0 u hu m hmk)
        obtain ⟨hσle, hσpos⟩ := H.past.2.1 m hmk
        have hσF0 : 0 ≤ T'.sigmaFlat m := Real.sqrt_nonneg _
        have hΩeq : T'.Omega m u = T'.clock m u * T'.sigmaS2 m := by
          unfold TowerData.clock; field_simp
        have hΩpos : 0 < T'.Omega m u := by rw [hΩeq]; exact mul_pos (by linarith) hσpos
        rw [abs_of_pos hΩpos, hΩeq]
        calc T'.clock m u * T'.sigmaS2 m ≤ 2.467 * (Real.exp 0.0046 * T'.sigmaFlat m) :=
              mul_le_mul hcl.le hσle hσpos.le (by norm_num)
          _ ≤ 3.3 * T'.sigmaFlat m := by
              have k1 := mul_le_mul_of_nonneg_right hexp46 hσF0; linarith
      · have hmk2 : m = k := le_antisymm hm hmk
        subst hmk2
        obtain ⟨-, -, -, hΩlo, hΩhi⟩ := (hs u hu).1.2
        rw [hσk']
        rw [abs_le]; constructor <;> linarith
    · refine chain_open_aux_split hL.stretch fun u hu ↦ ?_
      have h := ((F2 u hu m hm).2.2.2 h1).2.1
      have hγ : (T'.P m).gammaStar * T'.N m = 10 * T'.N m / T'.psi0 m := by
        unfold LayerParams.gammaStar TowerData.psi0; ring
      rw [hγ]
      have : 6.5 * T'.N m / T'.psi0 m ≤ 10 * T'.N m / T'.psi0 m :=
        div_le_div_of_nonneg_right (by linarith [hN m]) hψm.1.le
      linarith
    · intro u hu v hv
      have hγ : (T'.P m).gammaStar = 10 / T'.psi0 m := rfl
      rw [hγ]; exact hΦsq m h1 hm v hv u hu
  obtain ⟨hWB, hWc, hL, hΩk, hAk, hsup⟩ := hSC
  have hSCs : StageCond T T' k s := by
    refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) (hWc m hm1), fun m h1 hm ↦
        ⟨?_, fun hm1 ↦ ?_⟩,
      ?_, ?_, ?_⟩
    · refine ⟨hcore m (by omega) (hWB m hm2).toWindowsBcore, ?_⟩
      refine chain_open_aux_split (hWB m hm2).ratio fun u hu _ ↦ ?_
      exact ((F2 u hu m (by omega)).2.2.1 hm2).le
    · exact hLs m h1 hm (hL m h1 hm).1
    · refine ⟨chain_open_aux_split ((hL m h1 hm).2 hm1).tilt fun u hu ↦ ?_⟩
      obtain ⟨-, -, -, -, -, hτ0, hτ1⟩ := (F2 u hu m hm).2.1 hm1
      exact ⟨hτ0.le, hτ1.le⟩
    · exact chain_open_aux_split hΩk fun u hu ↦ ((hs u hu).1.2).2.2.2.1.le
    · refine chain_open_aux_split hAk fun u hu ↦ ?_
      obtain ⟨hlo, hhi⟩ := (F2 u hu k le_rfl).1
      exact ⟨hlo.le, hhi.le⟩
    · exact chain_open_aux_split hsup fun u hu ↦ ((hs u hu).1.2).1.le.trans (by linarith)
  refine ⟨hSCs, ((hs s hsS).1.2).2.1.le, ?_, ?_, ?_, ?_⟩
  · intro m h1 hm C₀ hC₀ hCg hH1T hH1Tk
    have htsJ : ts ∈ Icc (T'.tIn m) t₁ := ⟨htinT m (by omega), hts.2⟩
    obtain ⟨-, ⟨hRid, hRco⟩⟩ := hcoc m h1 hm
    have htm' : T'.t m = T.t m := ht m hm
    have htinE : T'.tIn m = T.tIn m := (hdict.2.1 m (by omega)).2
    have hH1' : T'.H1m m C₀ (T'.t m) := by
      intro s' hs' u hu
      have htmk : T.t m ≤ T.t k := by rw [← htm', ← htk']; exact hle m k hm le_rfl
      have hsk : s' ≤ T.t k := (hs'.2.trans (le_of_eq htm')).trans htmk
      have huk : u ≤ T.t k := (hu.2.trans (le_of_eq htm')).trans htmk
      have hg : ∀ w, w ≤ T.t k → T'.growth m w = T.growth m w := fun w hw ↦
        (hdict.2.2.2.2.2.1 m hm w hw).2.2.2.2.2.2.2.2.1
      rw [(hdict.2.2.2.2.2.2.2.2.1 m hm s' hsk u huk).2, hg s' hsk, hg u huk]
      exact hH1T s' ⟨by rw [← htinE]; exact hs'.1, by rw [← htm']; exact hs'.2⟩ u ⟨hu.1,
          by rw [← htm']; exact hu.2⟩
    have H' : TowerEstimates.TowerData.RInputs T T' k c βnext ts Cg Cε (Function.update C m C₀) :=
      ⟨H.hk, H.run, H.base, H.state, fun m' hm1' hmk' ↦ by
          rcases eq_or_ne m' m with h | h
          · subst h; rw [Function.update_self]; exact hH1'
          · rw [Function.update_of_ne h]; exact H.H1own m' hm1' hmk',
        H.pde, H.wfAt, H.jets, H.abs, H.linH2, H.cls, H.weak, H.park⟩
    obtain ⟨⟨R, hK, -⟩, -⟩ := hpde m h1 hm
    have h105 := (H'.h1m_of_isKinOn m h1 hm R hK).2.2
    rw [Function.update_self] at h105
    have hsub : Icc (T'.tIn m) s ⊆ Icc (T'.tIn m) t₁ := Icc_subset_Icc_right hst1
    exact chain_open_aux_corner (fun r hr s' hs' t' ht' ↦
        hRco r (hsub hr) s' (hsub hs') t' (hsub ht'))
      (hRid ts htsJ) ⟨htinT m (by omega), hsI.1⟩ (hGpos m h1 hm) h105
        (hH1c m h1 hm C₀ hC₀ hCg hH1T hH1Tk)
      fun u hu ↦ by
        obtain ⟨-, -, -, -, h5, h6, h7, h8, -⟩ := (F2 u hu m hm).2.2.2 h1
        exact ⟨h5.le, h6.le, h7.le, h8.le⟩
  · intro m h1 hm
    refine ⟨fun s' hs' u hu ↦ hΦsq m h1 hm u hu s' hs',
        chain_open_aux_split (hH2c m h1 hm).2 fun u hu ↦ ?_⟩
    obtain ⟨hlo, hhi, -⟩ := (F2 u hu m hm).2.2.2 h1
    have k1 := mul_le_mul_of_nonneg_right hrt2 (hN m).le
    exact ⟨by linarith, hhi.le⟩
  · intro m h1 hm
    refine chain_open_aux_split (hAmpc m h1 hm) fun u hu ↦ ?_
    obtain ⟨-, -, -, -, -, -, -, -, hlo, hhi⟩ := (F2 u hu m hm).2.2.2 h1
    exact ⟨hlo.le, hhi.le⟩
  · by_cases hms : ts < T'.manStart (k + 1)
    · obtain ⟨hs1, hs2⟩ := ((hs s hsS).1.2).2.2.1 hms
      refine ⟨by rw [min_eq_left hs1.le]; exact hs2.le, fun h ↦ absurd h (not_le.2 hs1)⟩
    · have hms0 : T'.manStart (k + 1) ≤ ts := not_lt.1 hms
      have hms' : T'.manStart (k + 1) ≤ s := hms0.trans hsI.1
      refine ⟨?_, fun _ ↦ hLenc.2 hms0⟩
      have h := hLenc.1
      rw [min_eq_right hms0] at h
      rw [min_eq_right hms']; exact h

/-- A covector with a forced dual transport deviates from the transported one by at most
`B C |u - v|`. -/
theorem child_records_aux_deform_aux_dev (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ)
    (ξ g : ℝ → R2) (hξ : ∀ t ∈ Icc t0 t1,
      HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (A t)) (ξ t) + g t) (Icc t0 t1) t)
    (B C : ℝ) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hB : ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B)
    (hC : ∀ r ∈ Icc t0 t1, ‖g r‖ ≤ C) :
    ∀ v ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖ξ u - ContinuousLinearMap.adjoint (Φ v u) (ξ v)‖ ≤
      B * C * |u - v| := by
  intro v hv u hu
  set J := Icc t0 t1
  set δ : R2 := ξ u - ContinuousLinearMap.adjoint (Φ v u) (ξ v) with hδ
  have hpair : ∀ x : R2, |inner ℝ (ξ u) x - inner ℝ (ξ v) (Φ v u x)| ≤ B * C * ‖x‖ * |u - v| := by
    intro x
    have hΦx : ∀ r ∈ J, HasDerivWithinAt (fun r ↦ Φ r u x) ((A r) (Φ r u x)) J r := by
      intro r hr
      have h1 := (hΦ.eqn u hu r hr).clm_apply (hasDerivWithinAt_const r J x)
      simpa using h1
    have hf : ∀ r ∈ J, HasDerivWithinAt (fun r ↦ inner ℝ (ξ r) (Φ r u x))
        (inner ℝ (g r) (Φ r u x)) J r := by
      intro r hr
      have h := (hξ r hr).inner ℝ (hΦx r hr)
      refine h.congr_deriv ?_
      rw [inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      ring
    have hbound : ∀ r ∈ J, ‖inner ℝ (g r) (Φ r u x)‖ ≤ B * C * ‖x‖ := by
      intro r hr
      calc ‖inner ℝ (g r) (Φ r u x)‖ ≤ ‖g r‖ * ‖Φ r u x‖ := norm_inner_le_norm _ _
        _ ≤ C * (B * ‖x‖) := mul_le_mul (hC r hr) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hB r hr u hu) (norm_nonneg _))) (norm_nonneg _) hC0
        _ = B * C * ‖x‖ := by ring
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound (convex_Icc t0 t1) hv hu
    rw [hΦ.init u hu] at h
    simp only [ContinuousLinearMap.coe_id', id_eq, Real.norm_eq_abs] at h
    calc |inner ℝ (ξ u) x - inner ℝ (ξ v) (Φ v u x)| ≤ B * C * ‖x‖ * ‖u - v‖ := h
      _ = B * C * ‖x‖ * |u - v| := by rw [Real.norm_eq_abs]
  have hδx : inner ℝ δ δ = inner ℝ (ξ u) δ - inner ℝ (ξ v) (Φ v u δ) := by
    rw [hδ, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖δ‖ ^ 2 ≤ B * C * ‖δ‖ * |u - v| := by
    rw [← real_inner_self_eq_norm_sq, hδx]
    exact (le_abs_self _).trans (hpair δ)
  by_cases h0 : ‖δ‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Every nonzero covector at `v` extends to a nonvanishing covector transported by the dual flow.
-/
theorem child_records_aux_deform_aux_twin (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ)
    (hA : ContinuousOn A (Icc t0 t1))
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) (v : ℝ) (hv : v ∈ Icc t0 t1)
    (ζ₀ : R2) (h0 : ζ₀ ≠ 0) :
    ∃ ζ : ℝ → R2, IsDualTransported A (Icc t0 t1) ζ ∧ ζ v = ζ₀ ∧
      (∀ w ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ζ u = ContinuousLinearMap.adjoint (Φ w u) (ζ w)) ∧
      ∀ u ∈ Icc t0 t1, ζ u ≠ 0 := by
  have hAc : ContinuousOn (fun t ↦ -(ContinuousLinearMap.adjoint (A t))) (Icc t0 t1) := by fun_prop
  obtain ⟨Ψ, hΨ⟩ := linPropagator_exists (fun t ↦ -(ContinuousLinearMap.adjoint (A t))) t0 t1 hAc
  refine ⟨fun u ↦ Ψ u v ζ₀, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h := (hΨ.eqn v hv u hu).clm_apply (hasDerivWithinAt_const u (Icc t0 t1) ζ₀)
    simpa using h
  · change Ψ v v ζ₀ = ζ₀; rw [hΨ.init v hv]; rfl
  · have hdual : ∀ t ∈ Icc t0 t1, HasDerivWithinAt (fun u ↦ Ψ u v ζ₀)
        (-(ContinuousLinearMap.adjoint (A t)) ((fun u ↦ Ψ u v ζ₀) t) + (fun _ ↦ (0 : R2)) t)
          (Icc t0 t1) t := by
      intro t ht
      have h := (hΨ.eqn v hv t ht).clm_apply (hasDerivWithinAt_const t (Icc t0 t1) ζ₀)
      simpa using h
    obtain ⟨B, hB⟩ : ∃ B, ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B := by
      have hjc := linPropagator_jointly_continuous A t0 t1 hA Φ hΦ
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjc
      exact ⟨B, fun r hr u hu ↦ hB (r, u) ⟨hr, hu⟩⟩
    intro w hw u hu
    have h := child_records_aux_deform_aux_dev A t0 t1 Φ hΦ (fun u ↦ Ψ u v ζ₀) (fun _ ↦ 0) hdual
      (max B 0) 0 (le_max_right _ _) le_rfl (fun r hr u hu ↦ (hB r hr u hu).trans (le_max_left _ _))
      (fun r _ ↦ by simp) w hw u hu
    simp only [mul_zero, zero_mul] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  · intro u hu hzero
    have hdual : ∀ t ∈ Icc t0 t1, HasDerivWithinAt (fun u ↦ Ψ u v ζ₀)
        (-(ContinuousLinearMap.adjoint (A t)) ((fun u ↦ Ψ u v ζ₀) t) + (fun _ ↦ (0 : R2)) t)
          (Icc t0 t1) t := by
      intro t ht
      have h := (hΨ.eqn v hv t ht).clm_apply (hasDerivWithinAt_const t (Icc t0 t1) ζ₀)
      simpa using h
    obtain ⟨B, hB⟩ : ∃ B, ∀ r ∈ Icc t0 t1, ∀ u ∈ Icc t0 t1, ‖Φ r u‖ ≤ B := by
      have hjc := linPropagator_jointly_continuous A t0 t1 hA Φ hΦ
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjc
      exact ⟨B, fun r hr u hu ↦ hB (r, u) ⟨hr, hu⟩⟩
    have h := child_records_aux_deform_aux_dev A t0 t1 Φ hΦ (fun u ↦ Ψ u v ζ₀) (fun _ ↦ 0) hdual
      (max B 0) 0 (le_max_right _ _) le_rfl (fun r hr u hu ↦ (hB r hr u hu).trans (le_max_left _ _))
      (fun r _ ↦ by simp) u hu v hv
    simp only [mul_zero, zero_mul] at h
    have hrep : Ψ v v ζ₀ = ContinuousLinearMap.adjoint (Φ u v) (Ψ u v ζ₀) :=
      sub_eq_zero.1 (norm_le_zero_iff.1 h)
    rw [hΨ.init v hv] at hrep
    apply h0
    have : (Ψ u v) ζ₀ = 0 := hzero
    simpa [this] using hrep

/-- A linear propagator restricts to a shorter interval. -/
private theorem child_records_aux_deform_aux_rflow (A : ℝ → (R2 →L[ℝ] R2))
    (t0 t1 τ : ℝ) (hτ : τ ≤ t1)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
      IsLinPropagator A (Icc t0 τ) Φ :=
  ⟨fun s hs ↦ hΦ.init s ⟨hs.1, hs.2.trans hτ⟩,
   fun s hs t ht ↦ (hΦ.eqn s ⟨hs.1, hs.2.trans hτ⟩ t ⟨ht.1, ht.2.trans hτ⟩).mono
     (Icc_subset_Icc_right hτ)⟩

/-- Dual transport restricts to a shorter interval. -/
private theorem child_records_aux_deform_aux_rdual (A : ℝ → (R2 →L[ℝ] R2))
    (t0 t1 τ : ℝ) (hτ : τ ≤ t1)
    (ξ : ℝ → R2) (h : IsDualTransported A (Icc t0 t1) ξ) : IsDualTransported A (Icc t0 τ) ξ :=
  fun t ht ↦ (h t ⟨ht.1, ht.2.trans hτ⟩).mono (Icc_subset_Icc_right hτ)

/-- A gradient within `ε` of the shear `Ω ξ̂ ⊗ ξ̂^⊥` moves `ξ` by at most `ε ‖ξ‖` under its adjoint.
-/
theorem child_records_aux_deform_aux_annih (Nf : R2 →L[ℝ] R2) (Ω ε : ℝ) (ξ : R2)
    (hE : ‖Nf - Ω • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec ξ)) (perp (unitVec ξ))‖ ≤ ε) :
    ‖ContinuousLinearMap.adjoint Nf ξ‖ ≤ ε * ‖ξ‖ := by
  set P : R2 →L[ℝ] R2 := ContinuousLinearMap.smulRight (innerSL ℝ (unitVec ξ))
      (perp (unitVec ξ)) with hP
  have hPadj : ContinuousLinearMap.adjoint (Ω • P) ξ = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, smul_apply,
      real_inner_smul_right, hP, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_right,
      frame2D_facts_aux_perp_unitVec, real_inner_smul_right, frame2D_facts_aux_inner_self_perp]
    ring
  have hsplit : ContinuousLinearMap.adjoint Nf ξ = ContinuousLinearMap.adjoint (Nf - Ω • P) ξ := by
    rw [map_sub, sub_apply, hPadj, sub_zero]
  rw [hsplit]
  calc ‖ContinuousLinearMap.adjoint (Nf - Ω • P) ξ‖ ≤
        ‖ContinuousLinearMap.adjoint (Nf - Ω • P)‖ * ‖ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Nf - Ω • P‖ * ‖ξ‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ε * ‖ξ‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)

/-- `e^0.01 ≤ 1.0101`. -/
theorem child_records_aux_deform_aux_e01 : Real.exp 0.01 ≤ 1.0101 := by cega

/-- The numerical step `1.034 + 1.07 (S + 2 I) ≤ 10 / ψ0` for a strain `S ≤ 2.2 + 5.7 / ψ0`. -/
private theorem child_records_aux_deform_aux_num (ψ0 S I : ℝ) (hψ : 0 < ψ0) (hψ1 : ψ0 ≤ 0.01)
    (hS : S ≤ 2.2 + 5.7 / ψ0) (hI : I ≤ 1e-3) :
    1.034 + 1.07 * (S + 2 * I) ≤ 10 / ψ0 := by
  have h1 : 1.034 + 1.07 * (S + 2 * I) ≤ 1.034 + 1.07 * (2.2 + 5.7 / ψ0 + 2e-3) := by nlinarith
  refine le_trans h1 ?_
  rw [show 1.034 + 1.07 * (2.2 + 5.7 / ψ0 + 2e-3) = (3.39014 * ψ0 + 6.099) / ψ0 from by
    field_simp [ne_of_gt hψ]
    ring]
  exact div_le_div_of_nonneg_right (by nlinarith) hψ.le

/-- The bootstrap step for the child's Jacobian: the weak bound `11 / psi0` on `[t₀, τ]` improves to
`10 / psi0`. -/
private theorem child_records_aux_deform_aux_core {κ : ℝ} {Pr : Profiles}
    (T' : TowerData κ Pr) (k : ℕ)
    (t₀ ts τ ε η : ℝ)
    (htIn : T'.tIn (k + 1) = t₀) (hτ : τ ∈ Icc t₀ ts)
    (hflow : IsLinPropagator (fun u ↦ T'.Dlt (k + 1) u) (Icc t₀ ts) (T'.Phi (k + 1)))
    (hcont : ContinuousOn (fun u ↦ T'.Dlt (k + 1) u) (Icc t₀ ts))
    (htr : ∀ u ∈ Icc t₀ ts, tr2 (T'.Dlt (k + 1) u) = 0)
    (hpar : IsDualTransported (fun u ↦ T'.Dlt (k + 1) u - fderiv ℝ (T'.uL k u) 0)
      (Icc t₀ ts) (T'.xi k))
    (hE : ∀ u ∈ Icc t₀ ts, ‖fderiv ℝ (T'.uL k u) 0 -
        (T'.Omega k u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T'.xi k u)))
          (perp (unitVec (T'.xi k u)))‖ ≤ ε)
    (hxi : ∀ i, i ≤ k → ∀ u ∈ Icc t₀ ts, T'.xi i u ≠ 0)
    (hΩc : ∀ i, i < k + 1 → ContinuousOn (T'.Omega i) (Icc t₀ ts))
    (hDM : ∀ u ∈ Icc t₀ ts, ‖T'.Dlt (k + 1) u -
        classMGradient (deriv T'.ψ u) (fun i ↦ T'.Omega i u)
          (fun i ↦ unitVec (T'.xi i u)) (k + 1)‖ ≤ η)
    (hr : ∀ u ∈ Icc t₀ ts, ∀ v ∈ Icc t₀ ts, ‖T'.xi k u‖ ≤ Real.exp 0.01 * ‖T'.xi k v‖)
    (hstrain : T'.strain (k + 1) t₀ ts ≤ 2.2 + 5.7 / T'.psi0 (k + 1))
    (hψ₀ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 0.01)
    (hlin : ε * (ts - t₀) ≤ 1e-3 * T'.psi0 (k + 1)) (hjet : η * (ts - t₀) ≤ 1e-3)
    (hweak : ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖T'.Phi (k + 1) u s‖ ≤ 11 / T'.psi0 (k + 1)) :
    ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖T'.Phi (k + 1) u s‖ ≤ 10 / T'.psi0 (k + 1) := by
  subst htIn
  obtain ⟨hτ0, hτ1⟩ := hτ
  obtain ⟨hψpos, hψle⟩ := hψ₀
  set ψ0 := T'.psi0 (k + 1)
  set t₀ := T'.tIn (k + 1)
  set A : ℝ → (R2 →L[ℝ] R2) := fun u ↦ T'.Dlt (k + 1) u
  set Φ := T'.Phi (k + 1)
  set ξ := T'.xi k
  set J := Icc t₀ τ
  have hJsub : J ⊆ Icc t₀ ts := Icc_subset_Icc_right hτ1
  have ht₀J : t₀ ∈ J := left_mem_Icc.2 hτ0
  have hflowτ : IsLinPropagator A J Φ := child_records_aux_deform_aux_rflow A t₀ ts τ hτ1 Φ hflow
  have hcontτ : ContinuousOn A J := hcont.mono hJsub
  have hparτ : IsDualTransported (fun u ↦ A u - fderiv ℝ (T'.uL k u) 0) J ξ :=
    child_records_aux_deform_aux_rdual _ t₀ ts τ hτ1 ξ hpar
  have hξne : ∀ u ∈ J, ξ u ≠ 0 := fun u hu ↦ hxi k le_rfl u (hJsub hu)
  obtain ⟨ζ, hζdual, hζ0, hζrep, hζne⟩ :=
    child_records_aux_deform_aux_twin A t₀ τ hcontτ Φ hflowτ t₀ ht₀J (ξ t₀) (hξne t₀ ht₀J)
  have hξeq : ∀ t ∈ J, HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (A t)) (ξ t) +
      ContinuousLinearMap.adjoint (fderiv ℝ (T'.uL k t) 0) (ξ t)) J t := by
    intro t ht
    refine (hparτ t ht).congr_deriv ?_
    rw [map_sub]
    simp only [sub_apply]
    abel
  have he := child_records_aux_deform_aux_e01
  set X := Real.exp 0.01 * ‖ξ t₀‖
  have hX0 : 0 ≤ X := by positivity
  have hξX : ∀ r ∈ J, ‖ξ r‖ ≤ X := fun r hrJ ↦ hr r (hJsub hrJ) t₀ (hJsub ht₀J)
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) (hE t₀ (hJsub ht₀J))
  have hη0 : 0 ≤ η := le_trans (norm_nonneg _) (hDM t₀ (hJsub ht₀J))
  have hg : ∀ r ∈ J, ‖ContinuousLinearMap.adjoint (fderiv ℝ (T'.uL k r) 0) (ξ r)‖ ≤ ε * X := by
    intro r hr
    have h1 := child_records_aux_deform_aux_annih (fderiv ℝ (T'.uL k r) 0) (T'.Omega k r) ε (ξ r)
        (hE r (hJsub hr))
    exact h1.trans (mul_le_mul_of_nonneg_left (hξX r hr) hε0)
  set B := 11 / ψ0
  have hB0 : 0 ≤ B := by positivity
  have hdev := child_records_aux_deform_aux_dev A t₀ τ Φ hflowτ ξ
    (fun r ↦ ContinuousLinearMap.adjoint (fderiv ℝ (T'.uL k r) 0) (ξ r)) hξeq B (ε * X) hB0
      (by positivity)
    (fun r hr u hu ↦ hweak u hu r hr) hg
  have hdevu : ∀ u ∈ J, ‖ξ u - ζ u‖ ≤ 0.0113 * ‖ξ u‖ := by
    intro u hu
    have h1 := hdev t₀ ht₀J u hu
    rw [← hζ0, ← hζrep t₀ ht₀J u hu] at h1
    have hut : |u - t₀| ≤ ts - t₀ := by
      rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    have h3 : ε * |u - t₀| ≤ 1e-3 * ψ0 := (mul_le_mul_of_nonneg_left hut hε0).trans hlin
    have h4 : B * (ε * |u - t₀|) ≤ 0.011 := by
      calc B * (ε * |u - t₀|) ≤ (11 / ψ0) * (1e-3 * ψ0) := mul_le_mul_of_nonneg_left h3 hB0
        _ = 0.011 := by field_simp; ring
    have h5 : X ≤ Real.exp 0.01 * (Real.exp 0.01 * ‖ξ u‖) :=
      mul_le_mul_of_nonneg_left (hr t₀ (hJsub ht₀J) u (hJsub hu)) (Real.exp_pos _).le
    have h6 : Real.exp 0.01 * (Real.exp 0.01 * ‖ξ u‖) ≤ 1.0101 * (1.0101 * ‖ξ u‖) := by
      have e2 : Real.exp 0.01 * Real.exp 0.01 ≤ 1.0101 * 1.0101 :=
        mul_le_mul he he (Real.exp_pos _).le (by norm_num)
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
    have h7 : B * (ε * X) * |u - t₀| = (B * (ε * |u - t₀|)) * X := by ring
    calc ‖ξ u - ζ u‖ ≤ B * (ε * X) * |u - t₀| := h1
      _ = (B * (ε * |u - t₀|)) * X := h7
      _ ≤ 0.011 * (1.0101 * (1.0101 * ‖ξ u‖)) := mul_le_mul h4 (h5.trans h6) hX0 (by norm_num)
      _ ≤ 0.0113 * ‖ξ u‖ := by nlinarith [norm_nonneg (ξ u)]
  have hζup : ∀ u ∈ J, ‖ζ u‖ ≤ 1.0113 * ‖ξ u‖ := by
    intro u hu
    have h := hdevu u hu
    calc ‖ζ u‖ = ‖ξ u - (ξ u - ζ u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖ξ u‖ + ‖ξ u - ζ u‖ := norm_sub_le _ _
      _ ≤ 1.0113 * ‖ξ u‖ := by linarith
  have hζlo : ∀ u ∈ J, 0.9887 * ‖ξ u‖ ≤ ‖ζ u‖ := by
    intro u hu
    have h := hdevu u hu
    have := norm_sub_norm_le (ξ u) (ζ u)
    linarith
  have hG : ∀ s ∈ J, ∀ u ∈ J, ‖ζ u‖ ≤ 1.034 * ‖ζ s‖ := by
    intro s hs u hu
    have h1 := hζup u hu
    have h2 := hr u (hJsub hu) s (hJsub hs)
    have h3 := hζlo s hs
    have h4 : ‖ξ u‖ ≤ 1.0101 * ‖ξ s‖ := by nlinarith [norm_nonneg (ξ s)]
    nlinarith [norm_nonneg (ξ s), norm_nonneg (ξ u)]
  have hW : ∀ s ∈ J, ∀ u ∈ J, ∀ τ₁ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤ 1.07 * ‖ζ τ₁‖ ^ 2 := by
    intro s hs u hu τ₁ hτ₁
    have hτ₁J : τ₁ ∈ J := ⟨hs.1.trans hτ₁.1, hτ₁.2.trans hu.2⟩
    have h1 := hζup u hu
    have h2 := hζup s hs
    have h3 := hζlo τ₁ hτ₁J
    have h4 : ‖ξ u‖ ≤ 1.0101 * ‖ξ τ₁‖ := by
      have := hr u (hJsub hu) τ₁ (hJsub hτ₁J); nlinarith [norm_nonneg (ξ τ₁)]
    have h5 : ‖ξ s‖ ≤ 1.0101 * ‖ξ τ₁‖ := by
      have := hr s (hJsub hs) τ₁ (hJsub hτ₁J); nlinarith [norm_nonneg (ξ τ₁)]
    have h6 : ‖ζ s‖ * ‖ζ u‖ ≤ (1.0113 * ‖ξ s‖) * (1.0113 * ‖ξ u‖) :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    have h7 : (1.0113 * ‖ξ s‖) * (1.0113 * ‖ξ u‖) ≤
        (1.0113 * (1.0101 * ‖ξ τ₁‖)) * (1.0113 * (1.0101 * ‖ξ τ₁‖)) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h9 : (0.9887 * ‖ξ τ₁‖) ^ 2 ≤ ‖ζ τ₁‖ ^ 2 := by
      have : 0 ≤ 0.9887 * ‖ξ τ₁‖ := by positivity
      nlinarith
    nlinarith [norm_nonneg (ξ τ₁)]
  have hset : StrainSetting A Φ ζ t₀ τ :=
    ⟨hτ0, hcontτ, fun t ht ↦ htr t (hJsub ht), hflowτ, hζdual, hζne⟩
  have hadd := T'.H2_additive_evaluation (k + 1) τ ζ hset 1.034 1.07 hG hW
    (fun _ ↦ η) continuousOn_const (fun u hu ↦ hDM u (hJsub hu))
    (fun i hi u hu ↦ hxi i (by omega) u (hJsub hu)) (fun i hi ↦ (hΩc i hi).mono hJsub)
  set f : ℝ → ℝ := fun σ ↦ ∑ i ∈ Finset.range (k + 1), |T'.Omega i σ|
  have hfc : ContinuousOn f (Icc t₀ ts) :=
    continuousOn_finsetSum (Finset.range (k + 1))
      (fun i hi ↦ continuous_abs.comp_continuousOn (hΩc i (Finset.mem_range.mp hi)))
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ ↦ Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have hfi : IntervalIntegrable f MeasureTheory.volume t₀ ts := by
    apply hfc.intervalIntegrable_of_Icc (hτ0.trans hτ1)
  have hSsub : ∀ s ∈ J, ∀ u ∈ J, s ≤ u → T'.strain (k + 1) s u ≤ 2.2 + 5.7 / ψ0 := by
    intro s hs u hu hsu
    refine le_trans ?_ hstrain
    unfold TowerData.strain
    exact intervalIntegral.integral_mono_interval hs.1 hsu (hu.2.trans hτ1)
      (Filter.Eventually.of_forall (fun σ ↦ hf0 σ)) hfi
  have hIsub : ∀ s ∈ J, ∀ u ∈ J, s ≤ u → (∫ σ in s..u, (fun _ ↦ η) σ) ≤ 1e-3 := by
    intro s hs u hu _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (u - s) * η ≤ (ts - t₀) * η := mul_le_mul_of_nonneg_right (by linarith [hs.1, hu.2]) hη0
    linarith [mul_comm η (ts - t₀)]
  intro s hs u hu
  rcases le_total s u with hsu | hus
  · obtain ⟨h1, -⟩ := hadd s hs u hu hsu
    exact h1.trans (child_records_aux_deform_aux_num ψ0 _ _ hψpos hψle (hSsub s hs u hu hsu)
        (hIsub s hs u hu hsu))
  · obtain ⟨-, h2⟩ := hadd u hu s hs hus
    exact h2.trans (child_records_aux_deform_aux_num ψ0 _ _ hψpos hψle (hSsub u hu s hs hus)
        (hIsub u hu s hs hus))

/-- The child's Jacobian is at most `10 / psi0 (k + 1)` on the whole interval, by continuity
induction. -/
private theorem child_records_aux_deform_aux_boot {κ : ℝ} {Pr : Profiles}
    (T' : TowerData κ Pr) (k : ℕ)
    (t₀ ts ε η : ℝ)
    (htIn : T'.tIn (k + 1) = t₀) (hts : t₀ ≤ ts)
    (hflow : IsLinPropagator (fun u ↦ T'.Dlt (k + 1) u) (Icc t₀ ts) (T'.Phi (k + 1)))
    (hcont : ContinuousOn (fun u ↦ T'.Dlt (k + 1) u) (Icc t₀ ts))
    (htr : ∀ u ∈ Icc t₀ ts, tr2 (T'.Dlt (k + 1) u) = 0)
    (hpar : IsDualTransported (fun u ↦ T'.Dlt (k + 1) u - fderiv ℝ (T'.uL k u) 0)
      (Icc t₀ ts) (T'.xi k))
    (hE : ∀ u ∈ Icc t₀ ts, ‖fderiv ℝ (T'.uL k u) 0 -
        (T'.Omega k u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T'.xi k u)))
          (perp (unitVec (T'.xi k u)))‖ ≤ ε)
    (hxi : ∀ i, i ≤ k → ∀ u ∈ Icc t₀ ts, T'.xi i u ≠ 0)
    (hΩc : ∀ i, i < k + 1 → ContinuousOn (T'.Omega i) (Icc t₀ ts))
    (hDM : ∀ u ∈ Icc t₀ ts, ‖T'.Dlt (k + 1) u -
        classMGradient (deriv T'.ψ u) (fun i ↦ T'.Omega i u)
          (fun i ↦ unitVec (T'.xi i u)) (k + 1)‖ ≤ η)
    (hr : ∀ u ∈ Icc t₀ ts, ∀ v ∈ Icc t₀ ts, ‖T'.xi k u‖ ≤ Real.exp 0.01 * ‖T'.xi k v‖)
    (hstrain : T'.strain (k + 1) t₀ ts ≤ 2.2 + 5.7 / T'.psi0 (k + 1))
    (hψ₀ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 0.01)
    (hlin : ε * (ts - t₀) ≤ 1e-3 * T'.psi0 (k + 1)) (hjet : η * (ts - t₀) ≤ 1e-3)
    (hjc : ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi (k + 1) p.1 p.2) (Icc t₀ ts ×ˢ Icc t₀ ts)) :
    ∀ s ∈ Icc t₀ ts, ∀ u ∈ Icc t₀ ts, ‖T'.Phi (k + 1) u s‖ ≤ 10 / T'.psi0 (k + 1) := by
  obtain ⟨hψpos, hψle⟩ := hψ₀
  set ψ0 := T'.psi0 (k + 1)
  set Φ := T'.Phi (k + 1)
  set c := 10 / ψ0 with hc
  set I := Icc t₀ ts
  have hcore : ∀ τ ∈ I, (∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖Φ u s‖ ≤ 11 / ψ0) →
      ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖Φ u s‖ ≤ c := fun τ hτ hweak ↦
    child_records_aux_deform_aux_core T' k t₀ ts τ ε η htIn hτ hflow hcont htr hpar hE hxi
      hΩc hDM hr hstrain
      ⟨hψpos, hψle⟩ hlin hjet hweak
  set P : ℝ → Prop := fun τ ↦ ∀ s ∈ I, ∀ u ∈ I, ‖Φ (min u τ) (min s τ)‖ ≤ c
  have hclip : ∀ τ ∈ I, ∀ s ∈ I, min s τ ∈ Icc t₀ τ :=
    fun τ hτ s hs ↦ ⟨le_min hs.1 hτ.1, min_le_right _ _⟩
  have hclipI : ∀ τ ∈ I, ∀ s ∈ I, min s τ ∈ I :=
    fun τ hτ s hs ↦ ⟨le_min hs.1 hτ.1, (min_le_left _ _).trans hs.2⟩
  have hPbox : ∀ τ ∈ I, P τ ↔ ∀ s ∈ Icc t₀ τ, ∀ u ∈ Icc t₀ τ, ‖Φ u s‖ ≤ c := by
    intro τ hτ
    constructor
    · intro h s hs u hu
      have h1 := h s ⟨hs.1, hs.2.trans hτ.2⟩ u ⟨hu.1, hu.2.trans hτ.2⟩
      rwa [min_eq_left hu.2, min_eq_left hs.2] at h1
    · intro h s hs u hu
      exact h _ (hclip τ hτ s hs) _ (hclip τ hτ u hu)
  have hPmono : ∀ σ ∈ I, ∀ τ ∈ I, σ ≤ τ → P τ → P σ := by
    intro σ hσ τ _ hστ hPτ s hs u hu
    have h1 := hPτ _ (hclipI σ hσ s hs) _ (hclipI σ hσ u hu)
    rwa [min_eq_left ((min_le_right u σ).trans hστ),
        min_eq_left ((min_le_right s σ).trans hστ)] at h1
  have ht₀I : t₀ ∈ I := left_mem_Icc.2 hts
  have h0 : P t₀ := by
    intro s hs u hu
    rw [min_eq_right hu.1, min_eq_right hs.1, hflow.init t₀ ht₀I]
    refine le_trans ContinuousLinearMap.norm_id_le ?_
    rw [hc, le_div_iff₀ hψpos]; linarith
  have hgc : ∀ s ∈ I, ∀ u ∈ I, ContinuousOn (fun t ↦ Φ (min u t) (min s t)) I := by
    intro s hs u hu
    have hm : ContinuousOn (fun t : ℝ ↦ (min u t, min s t)) I :=
      ((continuous_const.min continuous_id).prodMk
        (continuous_const.min continuous_id)).continuousOn
    have hmaps : MapsTo (fun t : ℝ ↦ (min u t, min s t)) I (I ×ˢ I) :=
      fun t ht ↦ ⟨hclipI t ht u hu, hclipI t ht s hs⟩
    exact hjc.comp hm hmaps
  have hPc : IsClosed {t | t ∈ I ∧ P t} := by
    have hEq : {t | t ∈ I ∧ P t} =
        I ∩ ⋂ s ∈ I, ⋂ u ∈ I, (I ∩ (fun t ↦ Φ (min u t) (min s t)) ⁻¹' {L | ‖L‖ ≤ c}) := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      constructor
      · rintro ⟨ht, h⟩; exact ⟨ht, fun s hs u hu ↦ ⟨ht, h s hs u hu⟩⟩
      · rintro ⟨ht, h⟩; exact ⟨ht, fun s hs u hu ↦ (h s hs u hu).2⟩
    rw [hEq]
    refine isClosed_Icc.inter (isClosed_biInter fun s hs ↦ isClosed_biInter fun u hu ↦ ?_)
    exact (hgc s hs u hu).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_le continuous_norm continuous_const)
  have hclosed : IsClosed {t ∈ Icc t₀ ts | ∀ σ ∈ Icc t₀ t, P σ} := by
    have hEq : {t ∈ Icc t₀ ts | ∀ σ ∈ Icc t₀ t, P σ} = {t | t ∈ I ∧ P t} := by
      ext t
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨ht, h⟩; exact ⟨ht, h t ⟨ht.1, le_rfl⟩⟩
      · rintro ⟨ht, h⟩; exact ⟨ht, fun σ hσ ↦ hPmono σ ⟨hσ.1, hσ.2.trans ht.2⟩ t ht hσ.2 h⟩
    rw [hEq]; exact hPc
  have hopen : ∀ t ∈ Ico t₀ ts, (∀ σ ∈ Icc t₀ t, P σ) → ∃ δ > 0, ∀ σ ∈ Ico t (t + δ),
      σ ≤ ts → P σ := by
    intro t ht hPt
    have htI : t ∈ I := ⟨ht.1, ht.2.le⟩
    have hP1 : P t := hPt t ⟨ht.1, le_rfl⟩
    have hbox := (hPbox t htI).1 hP1
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjc
    have hmarg : (0 : ℝ) < 1 / ψ0 := by positivity
    obtain ⟨δ, hδ, hδuc⟩ := Metric.uniformContinuousOn_iff.1 huc (1 / ψ0) hmarg
    refine ⟨δ, hδ, fun σ hσ hσts ↦ ?_⟩
    have hσI : σ ∈ I := ⟨ht.1.trans hσ.1, hσts⟩
    have hweak : ∀ s' ∈ Icc t₀ σ, ∀ u' ∈ Icc t₀ σ, ‖Φ u' s'‖ ≤ 11 / ψ0 := by
      intro s' hs' u' hu'
      have hs'I : s' ∈ I := ⟨hs'.1, hs'.2.trans hσts⟩
      have hu'I : u' ∈ I := ⟨hu'.1, hu'.2.trans hσts⟩
      have hq := hbox (min s' t) (hclip t htI s' hs'I) (min u' t) (hclip t htI u' hu'I)
      have hd : ∀ x ∈ Icc t₀ σ, dist x (min x t) < δ := by
        intro x hx
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
        rcases le_total x t with h | h
        · rw [min_eq_left h]; linarith [hσ.1, hσ.2]
        · rw [min_eq_right h]; linarith [hx.2, hσ.2]
      have hdist : dist ((u', s') : ℝ × ℝ) (min u' t, min s' t) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (hd u' hu') (hd s' hs')
      have hclose := hδuc (u', s') ⟨hu'I, hs'I⟩ (min u' t, min s' t) ⟨hclipI t htI u' hu'I,
          hclipI t htI s' hs'I⟩ hdist
      rw [dist_eq_norm] at hclose
      have : ‖Φ u' s'‖ ≤ ‖Φ (min u' t) (min s' t)‖ + ‖Φ u' s' - Φ (min u' t) (min s' t)‖ := by
        have := norm_add_le (Φ (min u' t) (min s' t)) (Φ u' s' - Φ (min u' t) (min s' t))
        rwa [add_sub_cancel] at this
      have h11 : c + 1 / ψ0 = 11 / ψ0 := by rw [hc]; ring
      linarith [hclose.le]
    exact (hPbox σ hσI).2 (hcore σ hσI hweak)
  have hall := Kit.continuity_induction t₀ ts hts P h0 hclosed hopen ts ⟨hts, le_rfl⟩
  exact (hPbox ts ⟨hts, le_rfl⟩).1 hall

/-- The inputs of the child's Jacobian bound read off a partial run: flow, strain, jet errors and
continuity. -/
private theorem child_records_aux_deform_aux_setup {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hψ₀ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 0.01)
    (hwfc : (T'.bg (k + 1) ts).WellFormed) :
    0 < κ ∧ 1 ≤ k ∧ T'.tIn (k + 1) = T.t k ∧ T.t k ≤ ts ∧
    IsLinPropagator (fun u ↦ T'.Dlt (k + 1) u) (Icc (T.t k) ts) (T'.Phi (k + 1)) ∧
    ContinuousOn (fun u ↦ T'.Dlt (k + 1) u) (Icc (T.t k) ts) ∧
    (∀ u ∈ Icc (T.t k) ts, tr2 (T'.Dlt (k + 1) u) = 0) ∧
    IsDualTransported (fun u ↦ T'.Dlt (k + 1) u - fderiv ℝ (T'.uL k u) 0)
      (Icc (T.t k) ts) (T'.xi k) ∧
    (∀ u ∈ Icc (T.t k) ts, ‖fderiv ℝ (T'.uL k u) 0 -
        (T'.Omega k u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T'.xi k u)))
          (perp (unitVec (T'.xi k u)))‖ ≤
        T'.epsJ Cε k * T'.sigmaFlat k) ∧
    (∀ i, i ≤ k → ∀ u ∈ Icc (T.t k) ts, T'.xi i u ≠ 0) ∧
    (∀ i, i < k + 1 → ContinuousOn (T'.Omega i) (Icc (T.t k) ts)) ∧
    (∀ u ∈ Icc (T.t k) ts, ‖T'.Dlt (k + 1) u -
        classMGradient (deriv T'.ψ u) (fun i ↦ T'.Omega i u)
          (fun i ↦ unitVec (T'.xi i u)) (k + 1)‖ ≤
        ∑ i ∈ Finset.range (k + 1), T'.epsJ Cε i * T'.sigmaFlat i) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi (k + 1) p.1 p.2) (Icc (T.t k) ts ×ˢ Icc (T.t k) ts) ∧
    (∀ u ∈ Icc (T.t k) ts, T'.xi k u = T'.N k • T'.xiN k u ∧ 0 < T'.N k) := by
  have hκ := hD.kpos
  have hk := hD.hk
  have hSR := hD.state.1
  have htk : T'.t k = T.t k := (hrun.1.times k le_rfl).1
  have htIn : T'.tIn (k + 1) = T.t k := by unfold TowerData.tIn; rw [Nat.add_sub_cancel]; exact htk
  have htks : T.t k ≤ ts := hts.1
  have htst : ts ≤ t₁ := hts.2
  obtain ⟨hscal1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hSR.t_mono
  have hti : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht' : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (hscal1 i hi).1
  have htk0 : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
  have hψcd : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1
  have hψc : ContinuousOn T'.ψ (Icc 0 ts) := hψcd.continuousOn.mono (Icc_subset_Icc_right htst)
  have hdiffS : DifferentiableAt ℝ T'.ψ ts := by
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le htst with h1 | h1
    · rw [h1]; exact hd1
    · exact ((hψcd.of_le (by norm_cast)).differentiableOn (by norm_num) ts
          ⟨htk0.le.trans htks, h1.le⟩).differentiableAt
        (Icc_mem_nhds (htk0.trans_le htks) h1)
  have hrunS : IsPartialRun T T' k c βnext ts :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun hSR.t_mono.monotoneOn
      ⟨htks, htst⟩ hdiffS
  obtain ⟨Rc, hKc, -⟩ := hrunS.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨_, -, hPDEts, -, -⟩ := hrec ts ⟨htks, le_rfl⟩
  obtain ⟨⟨Rk, hKk, -, Kk, hHk, _, -⟩, -⟩ := hPDEts k hk le_rfl
  have hwfk : (T'.bg k ts).WellFormed := hHk.wf
  have hflow : IsLinPropagator (fun u ↦ T'.Dlt (k + 1) u) (Icc (T.t k) ts) (T'.Phi (k + 1)) := by
    have h := TowerEstimates.TowerData.phi_isLinPropagator T' (k + 1) ts Rc hKc
    rwa [htIn] at h
  have hwfk' : 2 ≤ k + 1 → (T'.bg (k + 1 - 1) ts).WellFormed := fun _ ↦ by
    rw [Nat.add_sub_cancel]; exact hwfk
  have hmono' : 2 ≤ k + 1 → T'.tIn (k + 1 - 1) ≤ T'.tIn (k + 1) := fun _ ↦ by
    rw [Nat.add_sub_cancel, htIn]; change T'.t (k - 1) ≤ T.t k
    rw [ht' (k - 1) (by omega)]; exact hti (k - 1) k (by omega) le_rfl
  have hjets : ∀ u ∈ Icc (T.t k) ts, ∀ i, i ≤ k → SiteJetBounds T' (T'.epsJ Cε) i u := fun u hu ↦
    (hrec u hu).2.2.2.2
  have hdiffk : ∀ u ∈ Icc (T'.tIn (k + 1)) ts, DifferentiableAt ℝ (T'.uL (k + 1 - 1) u) 0 :=
    fun u hu ↦ by
    rw [Nat.add_sub_cancel]; rw [htIn] at hu; exact (hjets u hu k le_rfl).diffu
  obtain ⟨htr, hsplit, hDu, hDc⟩ :=
    TowerEstimates.TowerData.site_gradients_traceless T' (k + 1) (by omega) ts hwfc hwfk' hmono'
    (fun h ↦ absurd h (by omega))
  rw [htIn] at htr hsplit hDu hDc
  have hkin' : 2 ≤ k + 1 → ∃ R' : RecipeKin κ (T'.P (k + 1 - 1)).M (T'.bg (k + 1 - 1) ts),
      T'.IsKinOn (k + 1 - 1) ts R' :=
    fun _ ↦ by rw [Nat.add_sub_cancel]; exact ⟨Rk, hKk⟩
  have hpar := TowerEstimates.TowerData.parent_isDualTransported T' (k + 1) (by omega) ts
      (by rw [htIn]; exact htks) hwfc hwfk' hmono'
    hkin' (fun h ↦ absurd h (by omega)) hdiffk
  rw [htIn] at hpar
  simp only [Nat.add_sub_cancel] at hpar hsplit hDu
  have hE : ∀ u ∈ Icc (T.t k) ts, ‖fderiv ℝ (T'.uL k u) 0 -
      (T'.Omega k u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T'.xi k u)))
        (perp (unitVec (T'.xi k u)))‖ ≤
      T'.epsJ Cε k * T'.sigmaFlat k := by
    intro u hu
    have h := (hjets u hu k le_rfl).vel
    simp only [unitVec, one_div]
    exact h
  have hAf : ∀ i, i ≤ k → 0 < T'.Aflat i := fun i hi ↦ by
    rw [(hscal1 i hi).2.2.2.2.1]; exact hSR.Aflat_pos i hi
  have hxi : ∀ i, i ≤ k → ∀ u ∈ Icc (T.t k) ts, T'.xi i u ≠ 0 := by
    intro i hi u hu hzero
    obtain ⟨hSC, -, -, -, -⟩ := hrec u hu
    have hApos : 0 < T'.Agrad i u := by
      rcases eq_or_lt_of_le hi with heq | hlt
      · rw [heq]
        obtain ⟨h1, -⟩ := hSC.2.2.2.2.1 u ⟨hu.1, le_rfl⟩
        rw [le_div_iff₀ (hAf k le_rfl)] at h1
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) h1
      · have hmem : u ∈ Icc (T'.tIn i) u := ⟨by
          change T'.t (i - 1) ≤ u; rw [ht' (i - 1) (by omega)];
              exact (hti (i - 1) k (by omega) le_rfl).trans hu.1, le_rfl⟩
        have hg : T'.t i ≤ u := by rw [ht' i hi]; exact (hti i k hi le_rfl).trans hu.1
        have h1 : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad i u / T'.Aflat i := by
          rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
          · exact ((hSC.1 i hi2).grad u hmem hg).1
          · exact ((hSC.2.1 i (by omega)).grad u hmem hg).1
        rw [le_div_iff₀ (hAf i hi)] at h1
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf i hi)) h1
    unfold TowerData.Agrad at hApos
    rw [hzero, norm_zero, mul_zero] at hApos
    exact lt_irrefl _ hApos
  have hΩc : ∀ i, i < k + 1 → ContinuousOn (T'.Omega i) (Icc (T.t k) ts) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hi1
    · subst h0
      exact (chain_closed_aux_base_cont T' (htk0.le.trans htks) hψc).2.2.2.1.mono
          (Icc_subset_Icc_left htk0.le)
    · obtain ⟨⟨Ri, hKi, -, Ki, hHi, hGi, -⟩, -⟩ := hPDEts i hi1 (by omega)
      have hAf4 : 0 < T'.Aflat4 i := by
        have h := hGi.Aflat.1
        have hsτ : T'.tIn i ≤ ts := by
          change T'.t (i - 1) ≤ ts; rw [ht' (i - 1) (by omega)];
              exact (hti (i - 1) k (by omega) le_rfl).trans htks
        have heq : (T'.bg i ts).Aflat = T'.Aflat4 i := by
          simp only [TowerData.Aflat4, TowerData.Glt, Layer.Background.Aflat,
              Layer.Background.G, TowerData.bg,
            min_self, min_eq_left hsτ]
        rw [heq] at h; linarith
      have h :=
        (TowerEstimates.TowerData.reduced_continuity T' i hi1 hκ hAf4 ts Ri hKi hHi.wf).2.2.2.2.1
      refine h.mono (Icc_subset_Icc_left ?_)
      change T'.t (i - 1) ≤ T.t k
      rw [ht' (i - 1) (by omega)]
      exact hti (i - 1) k (by omega) le_rfl
  have hDM : ∀ u ∈ Icc (T.t k) ts, ‖T'.Dlt (k + 1) u -
      classMGradient (deriv T'.ψ u) (fun i ↦ T'.Omega i u) (fun i ↦ unitVec (T'.xi i u)) (k + 1)‖ ≤
      ∑ i ∈ Finset.range (k + 1), T'.epsJ Cε i * T'.sigmaFlat i := by
    intro u hu
    have h := (TowerEstimates.TowerData.site_coefficients_perturbed (T := T') (T'.epsJ Cε) (k + 1) u
      (fun i hi ↦ hjets u hu i (by omega))).1
    exact h
  have hjc : ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi (k + 1) p.1 p.2)
      (Icc (T.t k) ts ×ˢ Icc (T.t k) ts) := by
    have h := (hrun.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) (by omega) le_rfl).1
    rw [htIn] at h
    exact h.mono (Set.prod_mono (Icc_subset_Icc_right htst) (Icc_subset_Icc_right htst))
  have hN : ∀ u ∈ Icc (T.t k) ts, T'.xi k u = T'.N k • T'.xiN k u ∧ 0 < T'.N k := fun u _ ↦
    ⟨rfl, TowerEstimates.TowerData.amp_ode_aux_N_pos T' k⟩
  exact ⟨hκ, hk, htIn, htks, hflow, hDc, htr, hpar, hE, hxi, hΩc, hDM, hjc, hN⟩

/-- The child's Jacobian is at most `10 / psi0 (k + 1)` up to `ts`. -/
private theorem child_records_aux_deform {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hstrain : T'.strain (k + 1) (T.t k) ts ≤ 2.2 + 5.7 / T'.psi0 (k + 1))
    (hψ₀ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 0.01)
    (hwfc : (T'.bg (k + 1) ts).WellFormed)
    (hr : ∀ u ∈ Icc (T.t k) ts, ∀ v ∈ Icc (T.t k) ts, ‖T'.xiN k u‖ ≤ Real.exp 0.01 * ‖T'.xiN k v‖)
    (hlin : T'.epsJ Cε k * T'.sigmaFlat k * (ts - T.t k) ≤ 1e-3 * T'.psi0 (k + 1))
    (hjet : (∑ i ∈ Finset.range (k + 1), T'.epsJ Cε i * T'.sigmaFlat i) * (ts - T.t k) ≤ 1e-3) :
    ∀ s ∈ Icc (T'.tIn (k + 1)) ts, ∀ u ∈ Icc (T'.tIn (k + 1)) ts, ‖T'.Phi (k + 1) u s‖ ≤
      10 / T'.psi0 (k + 1) := by
  obtain ⟨_, _, htIn, htks, hflow, hcont, htr, hpar, hE, hxi, hΩc, hDM, hjc, hN⟩ :=
    child_records_aux_deform_aux_setup NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
      hψ₀ hwfc
  have hrξ : ∀ u ∈ Icc (T.t k) ts, ∀ v ∈ Icc (T.t k) ts, ‖T'.xi k u‖ ≤
      Real.exp 0.01 * ‖T'.xi k v‖ := by
    intro u hu v hv
    rw [(hN u hu).1, (hN v hv).1, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr u hu v hv) (norm_nonneg _)
  rw [htIn]
  exact child_records_aux_deform_aux_boot T' k (T.t k) ts (T'.epsJ Cε k * T'.sigmaFlat k)
    (∑ i ∈ Finset.range (k + 1), T'.epsJ Cε i * T'.sigmaFlat i) htIn htks hflow hcont htr hpar hE
      hxi hΩc hDM hrξ
    hstrain hψ₀ hlin hjet hjc

/-- The child's records up to `ts`: its Jacobian and wave vector bounds `H2m` and its layer bounds.
-/
theorem child_records {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hstrain : T'.strain (k + 1) (T.t k) ts ≤ 2.2 + 5.7 / T'.psi0 (k + 1))
    (hkhat : ∀ u ∈ Icc (T.t k) ts, T'.khat k u ∈ Icc (0.991 : ℝ) 1.002)
    (hcap : ∀ u ∈ Icc (T.t k) ts, |T'.childC k u| ≤ 6.4)
    (hland : T'.t (k + 1) = ts → T'.whatD (k + 1) ts = 0) (hnl : ts ≤ T'.t (k + 1))
    (hψ₀ : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 0.01) (hwfc : (T'.bg (k + 1) ts).WellFormed)
    (hr : ∀ u ∈ Icc (T.t k) ts, ∀ v ∈ Icc (T.t k) ts, ‖T'.xiN k u‖ ≤ Real.exp 0.01 * ‖T'.xiN k v‖)
    (hlin : T'.epsJ Cε k * T'.sigmaFlat k * (ts - T.t k) ≤ 1e-3 * T'.psi0 (k + 1))
    (hjet : (∑ i ∈ Finset.range (k + 1), T'.epsJ Cε i * T'.sigmaFlat i) * (ts - T.t k) ≤ 1e-3) :
    T'.H2m (k + 1) ts ∧ T'.IntervalL (k + 1) (T.t k) ts := by
  have htk : T'.t k = T.t k :=
    ((TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext t₁ hrun).1.times k le_rfl).1
  have htIn : T'.tIn (k + 1) = T.t k := htk
  have hdef := child_records_aux_deform NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
      hstrain hψ₀ hwfc hr hlin hjet
  obtain ⟨hψpos, hψle⟩ := hψ₀
  have hNpos : 0 < T'.N (k + 1) := by
    have : T'.N (k + 1) = (T'.P (k + 1)).N := by simp [TowerData.N]
    rw [this]; exact Real.exp_pos _
  have hstretch : ∀ u ∈ Icc (T'.tIn (k + 1)) ts,
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.N (k + 1) ≤ ‖T'.xi (k + 1) u‖ ∧
        ‖T'.xi (k + 1) u‖ ≤ 6.5 * T'.N (k + 1) / T'.psi0 (k + 1) := by
    intro u hu
    have hu' : u ∈ Icc (T.t k) ts := by rw [← htIn]; exact hu
    obtain ⟨hK1, hK2⟩ := hkhat u hu'
    have hw0 : T'.xiN k u ≠ 0 := by
      intro h0
      have : T'.khat k u = 0 := by unfold TowerData.khat; rw [h0]; simp
      linarith
    have hinner : ∀ a b : R2, inner ℝ a b = a 0 * b 0 + a 1 * b 1 := fun a b ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
    have hnsq : ∀ a : R2, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := fun a ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.norm_eq_abs,
          Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hp0 : ∀ a : R2, (perp a) 0 = -(a 1) := fun a ↦ by simp [perp, BoussinesqBlowup.e]
    have hp1 : ∀ a : R2, (perp a) 1 = a 0 := fun a ↦ by simp [perp, BoussinesqBlowup.e]
    obtain ⟨w, hw⟩ : ∃ w : R2, w = (‖T'.xiN k u‖)⁻¹ • T'.xiN k u := ⟨_, rfl⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : R2, ξ = T'.xiN (k + 1) u := ⟨_, rfl⟩
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← hnsq, hwn]; norm_num
    have hKdef : T'.khat k u = -(ξ 1) * w 0 + ξ 0 * w 1 := by
      unfold TowerData.khat; rw [← hw, ← hξ, hinner, hp0, hp1]
    have hCdef : T'.childC k u * T'.khat k u = T'.psi0 (k + 1) * (ξ 0 * w 0 + ξ 1 * w 1) := by
      have hk0 : T'.khat k u ≠ 0 := by linarith
      unfold TowerData.childC
      rw [← hw, ← hξ, show inner ℝ (perp ξ) w =
          T'.khat k u by unfold TowerData.khat; rw [← hw, ← hξ], hinner,
        div_mul_cancel₀ _ hk0]
    have hsq : ‖ξ‖ ^ 2 = (ξ 0 * w 0 + ξ 1 * w 1) ^ 2 + T'.khat k u ^ 2 := by grind
    have hξN : ‖T'.xi (k + 1) u‖ = T'.N (k + 1) * ‖ξ‖ := by
      rw [hξ]; simp only [TowerData.xi, norm_smul, Real.norm_of_nonneg hNpos.le]
    rw [hξN]
    have hξ0 : 0 ≤ ‖ξ‖ := norm_nonneg _
    constructor
    · have hlow : 0.991 ≤ ‖ξ‖ := by
        have hsqle : T'.khat k u ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg (ξ 0 * w 0 + ξ 1 * w 1)]
        have hKle : T'.khat k u ≤ ‖ξ‖ :=
          (pow_le_pow_iff_left₀ (by linarith) hξ0 two_ne_zero).1 hsqle
        linarith
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 0.991 := by cega
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.N (k + 1) ≤
            0.991 * T'.N (k + 1) := mul_le_mul_of_nonneg_right h2 hNpos.le
        _ ≤ ‖ξ‖ * T'.N (k + 1) := mul_le_mul_of_nonneg_right hlow hNpos.le
        _ = T'.N (k + 1) * ‖ξ‖ := mul_comm _ _
    · have hψI : T'.psi0 (k + 1) * (ξ 0 * w 0 + ξ 1 * w 1) =
          T'.childC k u * T'.khat k u := hCdef.symm
      have hCK : (T'.childC k u * T'.khat k u) ^ 2 ≤ (6.4 * 1.002) ^ 2 := by
        rw [mul_pow, mul_pow]
        have h1 : T'.childC k u ^ 2 ≤ 6.4 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap u hu') 2
        have h2 : T'.khat k u ^ 2 ≤ 1.002 ^ 2 := pow_le_pow_left₀ (by linarith) hK2 2
        exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      have hsq2 : (T'.psi0 (k + 1) * ‖ξ‖) ^ 2 ≤ 6.5 ^ 2 := by
        have hK2' : T'.khat k u ^ 2 ≤ 1.002 ^ 2 := pow_le_pow_left₀ (by linarith) hK2 2
        have hψ2 : T'.psi0 (k + 1) ^ 2 ≤ 0.01 ^ 2 := pow_le_pow_left₀ hψpos.le hψle 2
        calc (T'.psi0 (k + 1) * ‖ξ‖) ^ 2 = (T'.psi0 (k + 1) * (ξ 0 * w 0 + ξ 1 * w 1)) ^ 2 +
              T'.psi0 (k + 1) ^ 2 * T'.khat k u ^ 2 := by rw [mul_pow, hsq]; ring
          _ ≤ (6.4 * 1.002) ^ 2 + 0.01 ^ 2 * 1.002 ^ 2 := by
              rw [hψI]; exact add_le_add hCK (mul_le_mul hψ2 hK2' (by positivity) (by positivity))
          _ ≤ 6.5 ^ 2 := by norm_num
      have hle : T'.psi0 (k + 1) * ‖ξ‖ ≤ 6.5 :=
        (pow_le_pow_iff_left₀ (mul_nonneg hψpos.le hξ0) (by norm_num) two_ne_zero).1 hsq2
      rw [le_div_iff₀ hψpos]
      calc T'.N (k + 1) * ‖ξ‖ * T'.psi0 (k + 1) = T'.N (k + 1) * (T'.psi0 (k + 1) * ‖ξ‖) := by ring
        _ ≤ T'.N (k + 1) * 6.5 := mul_le_mul_of_nonneg_left hle hNpos.le
        _ = 6.5 * T'.N (k + 1) := by ring
  have hH2 : T'.H2m (k + 1) ts := ⟨hdef, hstretch⟩
  refine ⟨hH2, ?_⟩
  have hγ : (T'.P (k + 1)).gammaStar = 10 / T'.psi0 (k + 1) := rfl
  refine ⟨fun u hu htu ↦ ?_, fun u hu htu ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hu1 : u = T'.t (k + 1) := le_antisymm (hu.2.trans hnl) htu
    rw [hu1, show T'.Agrad (k + 1) (T'.t (k + 1)) = T'.Aflat (k + 1) from rfl]
    have hA : 0 ≤ T'.Aflat (k + 1) := by
      change 0 ≤ T'.Agrad (k + 1) (T'.t (k + 1)); unfold TowerData.Agrad; positivity
    constructor <;> linarith
  · have hu1 : u = T'.t (k + 1) := le_antisymm (hu.2.trans hnl) htu
    have hts1 : T'.t (k + 1) = ts := le_antisymm (hu1 ▸ hu.2) hnl
    have hW : T'.whatD (k + 1) u = 0 := by rw [hu1, hts1]; exact hland hts1
    have hΩ : T'.Omega (k + 1) u = 0 := by
      unfold TowerData.Omega; rw [ite_eq_right (by omega), hW]; ring
    rw [hΩ, abs_zero]; unfold TowerData.sigmaFlat; positivity
  · rw [hγ, div_mul_eq_mul_div]
    have hu' : u ∈ Icc (T'.tIn (k + 1)) ts := by rw [htIn]; exact hu
    have := (hstretch u hu').2
    calc ‖T'.xi (k + 1) u‖ ≤ 6.5 * T'.N (k + 1) / T'.psi0 (k + 1) := this
      _ ≤ 10 * T'.N (k + 1) / T'.psi0 (k + 1) :=
          div_le_div_of_nonneg_right (by nlinarith [hNpos]) hψpos.le
  · rw [hγ]
    have hu' : u ∈ Icc (T'.tIn (k + 1)) ts := by rw [htIn]; exact hu
    have hv' : v ∈ Icc (T'.tIn (k + 1)) ts := by rw [htIn]; exact hv
    exact hdef u hu' v hv'

end Tower
end BoussinesqBlowup
