/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.ChainOpen
import EulerBlowup.StageStep.NextStage.ChainPde
import EulerBlowup.StageStep.NextStage.DressedManoeuvre
import EulerBlowup.StageStep.NextStage.OlderLayerInputs

import EulerBlowup.StageStep.NextStage.ChainStep.Intervals
public import BoussinesqBlowup.StageStep.Landing.PreCrossing
public import EulerBlowup.StageStep.NextStage.Statement.Hypotheses

/-!
# The records along a ring chain step

`ChainAtTimeHyps` lists the four smallness conditions of a ring chain step that depend on the
current time `ts`. On the step the true shear of the parent is at most `1/100`, so the steering
rate stays at most `1/2`, and the burn-in amplitude of the child is close to `Aflat k`. From the
chain hypotheses and the stage conditions the records hold at every carried time, and the bulk of
the chain step gives the records, the carried facts, the Theorem R inputs, the exit and window
facts and the dressed manoeuvre.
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

/-- The rotation rate of a unit vector `u` under a class matrix: `⟨u, M (perp u)⟩` is
`-a - ∑_i A i ⟨u, perp (v i)⟩²`. -/
private theorem theoremHR_chain_at_aux_rateHalf_classM (a : ℝ) (A : ℕ → ℝ) (v : ℕ → R2)
    (m : ℕ) (u : R2)
    (hu : ‖u‖ = 1) :
    inner ℝ u ((Tower.classMGradient a A v m) (perp u)) = -a - ∑ i ∈ Finset.range m,
      A i * inner ℝ u (perp (v i)) ^ 2 := by
  have hJ : Tower.Jop (perp u) = -u := by
    rw [BoussinesqBlowup.TowerEstimates.classM_rates_J_aux,
        Layer.perp_perp]
  have hP : ∀ i, (ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i))) (perp u) =
      (inner ℝ (v i) (perp u)) • perp (v i) := by
    norm_num
  have hflip : ∀ i, inner ℝ (v i) (perp u) = -inner ℝ u (perp (v i)) := fun i ↦ by
    rw [(Tower.chain_drive_classfacts_aux_perp (v i) u).1, real_inner_comm]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  unfold Tower.classMGradient
  rw [add_apply, smul_apply, hJ, sum_apply, inner_add_right,
    inner_sum]
  have hterm : ∀ i ∈ Finset.range m,
      inner ℝ u (((A i) • ContinuousLinearMap.smulRight (innerSL ℝ (v i)) (perp (v i))) (perp u)) =
        -(A i * inner ℝ u (perp (v i)) ^ 2) := by
    intro i _
    rw [smul_apply, hP, inner_smul_right, inner_smul_right, hflip]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, inner_smul_right, inner_neg_right, huu]
  ring

/-- Pointwise bound on the true shear of layer `k`: `|StrueR k u|` is at most
`∑_i |A i| ‖unitVec (xiN k u) - unitVec (xi i u)‖² + E` when the fields are within `E` of the class
matrix. -/
private theorem theoremHR_chain_at_aux_rateHalf_pt (T' : TowerData g κc Pr) (k : ℕ)
    (hk : 1 ≤ k) (u : ℝ)
    (hu : T'.pl.tIn k ≤ u)
    (h0 : T'.pl.xiN k u ≠ 0) (A : ℕ → ℝ) (E : ℝ)
    (hE : ‖T'.pl.Dlt k u - Tower.classMGradient (deriv T'.pl.ψ u) A (fun i ↦
      Tower.unitVec (T'.pl.xi i u)) k‖ +
      ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ E) :
    |T'.StrueR k u| ≤ ∑ i ∈ Finset.range k, |A i| * ‖Tower.unitVec (T'.pl.xiN k u) -
        Tower.unitVec (T'.pl.xi i u)‖ ^ 2 + E := by
  have hû : ‖Tower.unitVec (T'.pl.xiN k u)‖ = 1 := Tower.frame2D_facts_aux_unit_norm _ h0
  have hD : (T'.nbg k u).D u = fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u) := by
    have h1 : (T'.nbg k u).D u =
        fderiv ℝ (fun x ↦ T'.Vlt k u (T'.nodeRel k u + x) -
          derivWithin (T'.node k) (Icc (T'.pl.tIn k) u) u) 0 := by
      simp only [TowerData.nbg, Layer.Background.D, min_self, max_eq_left hu]
    rw [h1, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hS : -inner ℝ (Tower.unitVec (T'.pl.xiN k u))
      ((fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (perp (Tower.unitVec (T'.pl.xiN k u)))) =
      deriv T'.pl.ψ u + T'.StrueR k u := by
    have h1 :=
      (TowerEstimates.argRate_unit (fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u)) (T'.pl.xiN k u) h0).1
    have hk0 : k ≠ 0 := by omega
    unfold TowerData.StrueR
    rw [ite_eq_right hk0, ← h1, Layer.perp_perp, smul_neg,
        sub_neg_eq_add,
        inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  obtain ⟨R, hRdef⟩ : ∃ R : R2 →L[ℝ] R2, R = fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u) -
      Tower.classMGradient (deriv T'.pl.ψ u) A (fun i ↦ Tower.unitVec (T'.pl.xi i u)) k := ⟨_, rfl⟩
  have hRle : ‖R‖ ≤ E := by
    have h1 : R = ((T'.nbg k u).D u - T'.pl.Dlt k u) +
        (T'.pl.Dlt k u - Tower.classMGradient (deriv T'.pl.ψ u) A (fun i ↦
          Tower.unitVec (T'.pl.xi i u)) k) := by
      cas
    rw [h1]
    exact (norm_add_le _ _).trans (by linarith)
  have hsplit : fderiv ℝ (T'.Vlt k u) (T'.nodeRel k u) =
      Tower.classMGradient (deriv T'.pl.ψ u) A (fun i ↦ Tower.unitVec (T'.pl.xi i u)) k + R := by
        rw [hRdef]; abel
  have hM := theoremHR_chain_at_aux_rateHalf_classM (deriv T'.pl.ψ u) A (fun i ↦
      Tower.unitVec (T'.pl.xi i u)) k _ hû
  rw [hsplit, add_apply, inner_add_right, hM] at hS
  have hSeq : T'.StrueR k u =
      (∑ i ∈ Finset.range k, A i * inner ℝ (Tower.unitVec (T'.pl.xiN k u))
        (perp (Tower.unitVec (T'.pl.xi i u))) ^ 2) -
      inner ℝ (Tower.unitVec (T'.pl.xiN k u)) (R (perp (Tower.unitVec (T'.pl.xiN k u)))) := by
        linarith
  have hRin : |inner ℝ (Tower.unitVec (T'.pl.xiN k u))
      (R (perp (Tower.unitVec (T'.pl.xiN k u))))| ≤ E := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hû, one_mul]
    refine (R.le_opNorm _).trans ?_
    rw [Tower.frame2D_facts_aux_norm_perp, hû, mul_one]
    exact hRle
  have hterm : ∀ i ∈ Finset.range k,
      |A i * inner ℝ (Tower.unitVec (T'.pl.xiN k u)) (perp (Tower.unitVec (T'.pl.xi i u))) ^ 2| ≤
      |A i| * ‖Tower.unitVec (T'.pl.xiN k u) - Tower.unitVec (T'.pl.xi i u)‖ ^ 2 := by
    intro i _
    rw [abs_mul, abs_sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h4 :=
      (Tower.chain_drive_classfacts_aux_perp (Tower.unitVec (T'.pl.xiN k u))
          (Tower.unitVec (T'.pl.xi i u))).2.2.2
    have h5 : ‖Tower.unitVec (T'.pl.xi i u)‖ ^ 2 ≤ 1 := by
      have := row13_growing_ring_s_lit3_4_aux_unit_le (T'.pl.xi i u)
      have h0' := norm_nonneg (Tower.unitVec (T'.pl.xi i u))
      nlinarith
    nlinarith
  rw [hSeq]
  refine (abs_sub _ _).trans ?_
  exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) hRin

set_option maxHeartbeats 400000 in
-- 212849 heartbeats: 18 `omega`, 5 `nlinarith`, 10 `linarith`; 210-line proof, 16-line statement
/-- On the step up to `w`, with the records and the field residual bound, the true shear of the
parent satisfies `|StrueR k u| ≤ 1/100`. -/
private theorem theoremHR_chain_at_aux_rateHalf_S
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k)
    (hNst : NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1))
    (hEk : ∀ u ∈ Ioo (T.pl.t k) w, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1))) :
    ∀ u ∈ Ioo (T.pl.t k) w, |T'.StrueR k u| ≤ 1 / 100 := by
  obtain ⟨hκ, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hsumσ, hεk,
      hψ0, hσpos, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  obtain ⟨-, hfrak, hψold, hnew, hsumA⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁)
      (ts := w) (hD := hD) (hrun := hrun)
    (hts := hw) (hrec := hrec) (haman := haman)
  have herr := manR_sched_aux_err0 (c := c) (T' := T') (t₁ := t₁) (ts := w) (hD := hD)
      (hrun := hrun) (hts := hw)
    (hrec := hrec) (haman := haman)
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htIn_le : ∀ u, T.pl.t k ≤ u → T'.pl.tIn k ≤ u := fun u hu ↦ by
    rw [htInk]; exact htkm1.le.trans hu
  have hψpos : ∀ i, i < k → 0 < T'.pl.psi0 (i + 1) := fun i hi ↦ (hψold i hi).1
  obtain ⟨hsz1, hsz2, hsz3, -⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  obtain ⟨he4, he42, -⟩ := Tower.chain_drive_man_budget_aux_expnum
  have hψeq : ∀ m, m ≤ k → T'.pl.psi0 m = T.pl.psi0 m := fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2
  have hdec : ∀ m, 1 ≤ m → m + 1 ≤ k → T'.pl.psi0 (m + 1) ≤ 4.86e-4 * T'.pl.psi0 m := by
    intro m hm1 hmk
    have hp : 0 < T'.pl.psi0 m := by
      have := hψpos (m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at this
    rw [hψeq (m + 1) hmk, hψeq m (by omega)] at *
    have h1 := (hsz1 (m + 1) (by omega) hmk).2.2.2
    have h2 := hsz3 m hm1 (by omega)
    have h3 := (hsz1 m hm1 (by omega)).2.2.1
    have h4 : 0 < T.pl.psi0Sched m := (hsz2 m hm1 (by omega)).1
    have hexp : Real.exp 0.042 * Real.exp (-0.042) = 1 := by rw [← Real.exp_add]; norm_num
    have h5 : T.pl.psi0Sched m ≤ Real.exp 0.042 * T.pl.psi0 m := by
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 0.042).le
      rw [← mul_assoc, hexp, one_mul] at this; exact this
    have h6 : T.pl.psi0Sched m ≤ 1.0439 * T.pl.psi0 m :=
      h5.trans (mul_le_mul_of_nonneg_right he42 hp.le)
    have h7 : T.pl.psi0 (m + 1) ≤ 1.000001 * (4.65e-4 * T.pl.psi0Sched m) :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he4 (by positivity)))
    calc T.pl.psi0 (m + 1) ≤ 1.000001 * (4.65e-4 * T.pl.psi0Sched m) := h7
      _ ≤ 1.000001 * (4.65e-4 * (1.0439 * T.pl.psi0 m)) := by linarith
      _ ≤ 4.86e-4 * T.pl.psi0 m := by nlinarith
  have htail : ∀ i, i < k → ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) ≤
      1.0005 * T'.pl.psi0 (i + 1) := by
    have key : ∀ d i, i + d + 1 = k → ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) ≤
        1.0005 * T'.pl.psi0 (i + 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have : Finset.Ico i k = {i} := by rw [← hi]; simp
        rw [this, Finset.sum_singleton]
        have := hψpos i (by omega); linarith
      | succ d ih =>
        intro i hi
        have hik : i < k := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hik]
        have h1 := ih (i + 1) (by omega)
        have h2 := hdec (i + 1) (by omega) (by omega)
        have := hψpos i hik
        linarith
    intro i hi
    exact key (k - i - 1) i (by omega)
  have hAMj : ∀ j, 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL Cn j * (T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j) ≤ 2e-3 := by
    intro j hj1 hNj
    have hβ := (T'.pl.P j).β_pos
    have hβle := (T'.pl.P j).β_le
    have hCn : 0 < Cn (T'.pl.P j).β := by
      have h1 := hD.cg _ hβ hβle; have h2 := hD.cn (T'.pl.P j).β
      have : 0 < 8 / (T'.pl.P j).β + 4 := by positivity
      linarith
    have hNR := (hD.ndom _ hβ hβle).2.trans hNj
    obtain ⟨-, hAbs⟩ := nstarRing_spec _ Cn Kc _ _ hβ hβle hCn hNR
    have hNj' : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
    have hP : T'.gaugeL Cn j = Tower.gaugeP (Cn (T'.pl.P j).β) (T'.pl.N j) := by
      simp [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hNj']
    have hNpos : 0 < T'.pl.N j := by rw [hNj']; unfold Layer.LayerParams.N; exact Real.exp_pos _
    have hlogN : 0 ≤ Real.log (T'.pl.N j) := by
      have h14 := hAbs.abs14
      have hl : 0 ≤ Real.log (1 / (T'.pl.P j).β) :=
        Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
      by_contra hneg
      push Not at hneg
      nlinarith
    have hN1 : 1 ≤ T'.pl.N j := by rwa [Real.log_nonneg_iff hNpos] at hlogN
    have hexp : T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) ≤ T'.pl.N j ^ (-((T'.pl.P j).β / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h13 := hAbs.abs13
    rw [← hP] at h13
    calc T'.gaugeL Cn j * (T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j)
        = T'.gaugeL Cn j ^ 2 * T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) := by ring
      _ ≤ T'.gaugeL Cn j ^ 2 * T'.pl.N j ^ (-((T'.pl.P j).β / 2)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ ≤ 2e-3 := h13
  have hNstk : NStar (T'.pl.P k).β ≤ T'.pl.N k := by
    have hPk : T'.pl.P k = T.pl.P k := (hscal1 k le_rfl).2.2.1
    rw [hPk, (hscal1 k le_rfl).2.2.2.1]
    exact hD.thr k hk le_rfl
  have hAM : T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) ≤ 4e-3 := by
    have h1 := hAMj k hk hNstk
    have h2 := hAMj (k + 1) (by omega) hNst
    linarith
  have hexp1 : Real.exp (1e-7 : ℝ) ≤ 1.0000002 := by cega
  have hSb : ∀ u ∈ Ioo (T.pl.t k) w, |T'.StrueR k u| ≤ 1 / 100 := by
    intro u hu
    have huI : u ∈ Icc (T.pl.t k) w := Ioo_subset_Icc_self hu
    obtain ⟨-, -, hSJu⟩ := hrec u huI
    obtain ⟨hN, hxine, hxiNne, hunit, -, -⟩ := manR_sched_aux_units (c := c) (T' := T') (t₁ := t₁)
        (ts := w) (hD := hD)
      (hrun := hrun) (hts := hw) (hrec := hrec) (haman := haman) (t := u) (htI := huI)
    obtain ⟨hΩold, -, -, -, -, -, -, -⟩ := manR_sched_aux_windows (c := c) (T' := T') (t₁ := t₁)
        (ts := w) (hD := hD)
      (hrun := hrun) (hts := hw) (hrec := hrec) (u := u) (hu := huI)
    have hfs := manR_sched_aux_fanstep (c := c) (T' := T') (t₁ := t₁) (ts := w) (hD := hD)
      (hrun := hrun) (hts := hw) (hrec := hrec) (haman := haman) (t := u) (htI := huI)
    have hsite := chainR_drive_window_aux_site T' (T'.epsJRing Cε) k u (fun i' hi' ↦ hSJu i' hi'.le)
    have hpt := theoremHR_chain_at_aux_rateHalf_pt T' k hk u (htIn_le u hu.1.le) (hxiNne k le_rfl)
      (fun i' ↦ T'.conjFactor i' u * T'.pl.Omega i' u) _ (add_le_add hsite (hEk u hu))
    have hûeq : Tower.unitVec (T'.pl.xiN k u) = Tower.unitVec (T'.pl.xi k u) := by
      rw [show T'.pl.xi k u = T'.pl.N k • T'.pl.xiN k u from rfl,
          BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _ (hN k)]
    rw [hûeq] at hpt
    have hstep : ∀ j, j < k → ‖Tower.unitVec (T'.pl.xi j u) - Tower.unitVec (T'.pl.xi (j + 1) u)‖ ≤
        0.312 * T'.pl.psi0 (j + 1) := by
      intro j hj
      have h := hfs j hj
      have hp := (hψpos j hj).le
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
    have hchain : ∀ i, i ≤ k → ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ≤
        0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) := by
      have key : ∀ d i, i + d = k → ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ≤
          0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) := by
        intro d
        induction d with
        | zero =>
          intro i hi
          rw [Nat.add_zero] at hi
          subst hi
          simp
        | succ d ih =>
          intro i hi
          have hik : i < k := by omega
          rw [Finset.sum_eq_sum_Ico_succ_bot hik, mul_add]
          have h1 := ih (i + 1) (by omega)
          have h2 := hstep i hik
          calc ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖
              ≤ ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi (i + 1) u)‖ +
                ‖Tower.unitVec (T'.pl.xi (i + 1) u) - Tower.unitVec (T'.pl.xi i u)‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ 0.312 * ∑ j ∈ Finset.Ico (i + 1) k, T'.pl.psi0 (j + 1) +
                0.312 * T'.pl.psi0 (i + 1) := by
                rw [norm_sub_rev (Tower.unitVec (T'.pl.xi (i + 1) u))]; exact add_le_add h1 h2
            _ = 0.312 * T'.pl.psi0 (i + 1) + 0.312 * ∑ j ∈ Finset.Ico (i + 1) k,
                T'.pl.psi0 (j + 1) := by ring
      intro i hi
      exact key (k - i) i (by omega)
    have hterm : ∀ i ∈ Finset.range k, |T'.conjFactor i u * T'.pl.Omega i u| *
        ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ^ 2 ≤
          0.02601 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by
      intro i hi
      have hik := Finset.mem_range.1 hi
      obtain ⟨hc1, hc2⟩ := (hSJu i hik.le).conj
      have hcpos : 0 < T'.conjFactor i u := lt_of_lt_of_le (Real.exp_pos _) hc1
      have hA : |T'.conjFactor i u * T'.pl.Omega i u| ≤ 2.631 * T'.pl.sigmaFlat i := by
        rw [abs_mul, abs_of_pos hcpos]
        have hΩ := hΩold i hik
        have hσ0 : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
        calc T'.conjFactor i u * |T'.pl.Omega i u| ≤ 1.0000002 * (2.63 * T'.pl.sigmaFlat i) :=
              mul_le_mul (hc2.trans hexp1) hΩ (abs_nonneg _) (by norm_num)
          _ ≤ 2.631 * T'.pl.sigmaFlat i := by nlinarith
      have hd : ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ≤
          0.3122 * T'.pl.psi0 (i + 1) := by
        have h1 := hchain i hik.le
        have h2 := htail i hik
        have := hψpos i hik
        nlinarith
      have hd2 : ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ^ 2 ≤
          (0.3122 * T'.pl.psi0 (i + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      obtain ⟨-, -, hpp⟩ := hψold i hik
      have hσ0 : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
      have ha0 : 0 ≤ T.pl.frakA i ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_nonneg (by linarith [(hfrak i hik.le).1]) _
      calc |T'.conjFactor i u * T'.pl.Omega i u| * ‖Tower.unitVec (T'.pl.xi k u) -
            Tower.unitVec (T'.pl.xi i u)‖ ^ 2
          ≤ (2.631 * T'.pl.sigmaFlat i) * (0.3122 * T'.pl.psi0 (i + 1)) ^ 2 :=
            mul_le_mul hA hd2 (sq_nonneg _) (by positivity)
        _ = 2.631 * 0.3122 ^ 2 * (T'.pl.sigmaFlat i * T'.pl.psi0 (i + 1) ^ 2) := by ring
        _ ≤ 2.631 * 0.3122 ^ 2 * (0.1014 * T.pl.frakA i ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpp (by norm_num)
        _ ≤ 0.02601 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by nlinarith
    have hsumk : (∑ i ∈ Finset.range k, T.pl.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
      refine le_trans ?_ hsumA
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.le_succ k))
        (fun i hi _ ↦
          Real.rpow_nonneg
          (by linarith [(hfrak i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).1]) _)
    have hfan : ∑ i ∈ Finset.range k, |T'.conjFactor i u * T'.pl.Omega i u| *
        ‖Tower.unitVec (T'.pl.xi k u) - Tower.unitVec (T'.pl.xi i u)‖ ^ 2 ≤ 0.004 := by
      calc _ ≤ ∑ i ∈ Finset.range k,
            0.02601 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := Finset.sum_le_sum hterm
        _ = 0.02601 * ∑ i ∈ Finset.range k, T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ 0.02601 * 0.151 := mul_le_mul_of_nonneg_left hsumk (by norm_num)
        _ ≤ 0.004 := by norm_num
    linarith [hpt, hfan, herr, hAM]
  exact hSb

/-- After the manoeuvre start the steering rate is at most `|StrueR k| + 1.1·10⁻⁴`. -/
private theorem theoremHR_chain_at_aux_rateHalf_M
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) :
    T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T'.pl.manStart (k + 1)) w, |deriv T'.pl.ψ u| ≤
      |T'.StrueR k u| + 1.1e-4 := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, _, _, _, hψ0, _, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  obtain ⟨-, hfrak, _, hnew, _⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁) (ts := w)
      (hD := hD) (hrun := hrun)
    (hts := hw) (hrec := hrec) (haman := haman)
  intro hms u hu
  obtain ⟨⟨ψref, pe, -, hlaw, hdec, -, hpe', -⟩, -⟩ := hdm hms
  obtain ⟨-, -, -, hϖlo, -, hσk, -⟩ := manR_sched_aux_link (c := c) (T' := T') (t₁ := t₁)
      (ts := w) (hD := hD)
    (hrun := hrun) (hts := hw) (hrec := hrec) (haman := haman) (hms := hms)
  obtain ⟨_, -, hϖψ, -⟩ := hnew hms
  have hϖ : 0 < T'.pl.varpiS k := by
    have : 0 < Real.exp (-(5e-7 : ℝ)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) := by positivity
    linarith
  have hslow_mem : T'.pl.slow k u ∈ Icc 0 (T'.pl.slow k w) := by
    obtain ⟨h1, h2⟩ := manR_sched_aux_slow (k := k) T' hϖ u w hu.1.le hu.2.le
    exact ⟨h1, h2⟩
  obtain ⟨hped, hpeb⟩ := hpe' (T'.pl.slow k u) hslow_mem
  have hslowf : T'.pl.slow k = fun t' ↦ T'.pl.varpiS k * (t' - T'.pl.manStart (k + 1)) := by rfl
  have hslowd : HasDerivAt (T'.pl.slow k) (T'.pl.varpiS k) u := by
    rw [hslowf]
    have h := ((hasDerivAt_id u).sub_const (T'.pl.manStart (k + 1))).const_mul (T'.pl.varpiS k)
    simpa using h
  have hcomp : HasDerivAt (fun t' ↦ pe (T'.pl.slow k t'))
      (deriv pe (T'.pl.slow k u) * T'.pl.varpiS k) u :=
    hped.hasDerivAt.comp u hslowd
  have href : HasDerivAt ψref (-(T'.StrueR k u)) u :=
    (hlaw u ⟨hu.1.le, hu.2.le.trans hw.2⟩).hasDerivAt (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 hw.2))
  have hev : T'.pl.ψ =ᶠ[nhds u] fun t' ↦ ψref t' + pe (T'.pl.slow k t') := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t' ht'
    exact hdec t' ⟨ht'.1.le, ht'.2.le⟩
  have hψd : HasDerivAt T'.pl.ψ (-(T'.StrueR k u) + deriv pe (T'.pl.slow k u) * T'.pl.varpiS k) u :=
    (href.add hcomp).congr_of_eventuallyEq hev
  rw [hψd.deriv]
  have hfrakk : (28000000000000000000000000000 : ℝ) ≤ T.pl.frakA k := by
    obtain ⟨-, -, -, hA1, -, -⟩ := manR_sched_aux_sched (k := k) (hD := hD)
    have hmono : ∀ d, 1 + d ≤ k → T.pl.frakA 1 ≤ T.pl.frakA (1 + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        obtain ⟨_, -, hstep⟩ := hfrak (1 + (d + 1)) hd
        have h2 := hstep (by omega)
        rw [show 1 + (d + 1) - 1 = 1 + d by omega] at h2
        nlinarith
    have := hmono (k - 1) (by omega)
    rw [show 1 + (k - 1) = k by omega] at this
    linarith
  have hfpos : 0 < T.pl.frakA k := by linarith
  have hak : T.pl.frakA k ^ (-(1 / 6 : ℝ)) ≤ 2e-5 := by
    have hy0 : 0 ≤ T.pl.frakA k ^ (1 / 6 : ℝ) := Real.rpow_nonneg hfpos.le _
    have hy : (T.pl.frakA k ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = T.pl.frakA k := by cas
    have h6 : (50000 : ℝ) ≤ T.pl.frakA k ^ (1 / 6 : ℝ) := by
      have h1 : (50000 : ℝ) ^ (6 : ℕ) ≤ (T.pl.frakA k ^ (1 / 6 : ℝ)) ^ (6 : ℕ) := by linarith
      exact (pow_le_pow_iff_left₀ (by norm_num) hy0 (by norm_num)).1 h1
    rw [Real.rpow_neg hfpos.le]
    calc (T.pl.frakA k ^ (1 / 6 : ℝ))⁻¹ ≤ (50000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h6
      _ = 2e-5 := by norm_num
  have hE : |deriv pe (T'.pl.slow k u) * T'.pl.varpiS k| ≤ 1.1e-4 := by
    rw [abs_mul, abs_of_pos hϖ]
    have hϖeq : T'.pl.varpiS k =
        T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := rfl
    calc |deriv pe (T'.pl.slow k u)| * T'.pl.varpiS k ≤
          (50 * T'.pl.psi0 (k + 1)) * T'.pl.varpiS k :=
          mul_le_mul_of_nonneg_right hpeb hϖ.le
      _ = 50 * (Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) *
          T'.pl.psi0 (k + 1) ^ 2) := by rw [hϖeq]; ring
      _ ≤ 50 * (0.1085 * T.pl.frakA k ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hϖψ (by norm_num)
      _ ≤ 50 * (0.1085 * 2e-5) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hak (by norm_num)) (by norm_num)
      _ ≤ 1.1e-4 := by norm_num
  calc |-(T'.StrueR k u) + deriv pe (T'.pl.slow k u) * T'.pl.varpiS k|
      ≤ |-(T'.StrueR k u)| + |deriv pe (T'.pl.slow k u) * T'.pl.varpiS k| := abs_add_le _ _
    _ ≤ |T'.StrueR k u| + 1.1e-4 := by rw [abs_neg]; exact add_le_add le_rfl hE

/-- The steering rate stays at most `1/2` on the step up to `w`. -/
theorem theoremHR_chain_at_aux_rateHalf
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (w : ℝ) (hw : w ∈ Icc (T.pl.t k) t₁) (htkw : T.pl.t k < w)
    (hrec : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ w → aPrevNext = T'.pl.frakAman k)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
    (hNst : NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1))
    (hEk : ∀ u ∈ Ioo (T.pl.t k) w, ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
        T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
          T'.gaugeL Cn (k + 1))) :
    ∀ u ∈ Icc (T.pl.t k) w, |deriv T'.pl.ψ u| ≤ 1 / 2 := by
  obtain ⟨_, hk, _, ht0D, htks, htst, _, _, _, _, _, _, _, _, _, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  obtain ⟨-, _, _, _, _⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁) (ts := w)
      (hD := hD) (hrun := hrun)
    (hts := hw) (hrec := hrec) (haman := haman)
  have hrun' := hrun
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, hwin, hsmooth,
      ⟨_, hdifft₁, -⟩, -, -, -, -, -, -⟩ := hrun'
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htk0 : 0 < T.pl.t k := by
    have h := hSR.t_mono (show (0 : ℕ) ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
      (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) (by omega)
    rwa [hSR.t_zero] at h
  have hSb := theoremHR_chain_at_aux_rateHalf_S K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext
    hD c T' t₁ hrun w hw hrec haman hNst hEk
  have hdM := theoremHR_chain_at_aux_rateHalf_M K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
      βnext Λnext aPrevNext
    hD c T' t₁ hrun w hw hrec haman hdm
  have hdW : ∀ u ∈ Ioo (T.pl.t k) (min w (T'.pl.manStart (k + 1))), deriv T'.pl.ψ u =
      -(T'.StrueR k u) := by
    intro u hu
    have hu1 : u < min t₁ (T'.pl.manStart (k + 1)) := lt_of_lt_of_le hu.2 (min_le_min hw.2 le_rfl)
    exact ((hwin u ⟨hu.1.le, hu1.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu1)).deriv
  have ht₁pos : (0 : ℝ) < t₁ := htk0.trans_le (htks.trans htst)
  have hU01 : UniqueDiffOn ℝ (Icc (0 : ℝ) t₁) := uniqueDiffOn_Icc ht₁pos
  have hcW : ContinuousOn (derivWithin T'.pl.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
    hsmooth.continuousOn_derivWithin hU01 (by simp)
  have hderiv_eq : ∀ x ∈ Icc (T.pl.t k) w, deriv T'.pl.ψ x = derivWithin T'.pl.ψ (Icc 0 t₁) x := by
    intro x hx
    have hx0 : x ∈ Icc (0 : ℝ) t₁ := ⟨htk0.le.trans hx.1, hx.2.trans hw.2⟩
    have hdx : DifferentiableAt ℝ T'.pl.ψ x := by
      rcases eq_or_lt_of_le (hx.2.trans hw.2) with h | h
      · rw [h]; exact hdifft₁
      · exact ((hsmooth.differentiableOn (by simp)) x hx0).differentiableAt
            (Icc_mem_nhds (htk0.trans_le hx.1) h)
    exact (hdx.derivWithin (hU01 x hx0)).symm
  have hcont : ContinuousOn (deriv T'.pl.ψ) (Icc (T.pl.t k) w) :=
    (hcW.mono (Icc_subset_Icc htk0.le hw.2)).congr hderiv_eq
  intro u hu
  have hm_gt : T.pl.t k < min w (T'.pl.manStart (k + 1)) := lt_min htkw ht0D
  have hmw : min w (T'.pl.manStart (k + 1)) ≤ w := min_le_left _ _
  have h1 : ∀ x ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), |deriv T'.pl.ψ x| ≤ 1 / 100 :=
    Tower.chain_drive_classfacts_aux_closure (deriv T'.pl.ψ) (T.pl.t k) _ (1 / 100) hm_gt
      (hcont.mono (Icc_subset_Icc le_rfl hmw))
      (fun x hx ↦ by rw [hdW x hx, abs_neg]; exact hSb x ⟨hx.1, lt_of_lt_of_le hx.2 hmw⟩)
  rcases le_or_gt u (min w (T'.pl.manStart (k + 1))) with hle | hgt
  · exact (h1 u ⟨hu.1, hle⟩).trans (by norm_num)
  · have hms_lt : T'.pl.manStart (k + 1) < w := by grind
    have hmeq : min w (T'.pl.manStart (k + 1)) = T'.pl.manStart (k + 1) := min_eq_right hms_lt.le
    rw [hmeq] at hgt
    have h2 : ∀ x ∈ Icc (T'.pl.manStart (k + 1)) w, |deriv T'.pl.ψ x| ≤ 1 / 50 :=
      Tower.chain_drive_classfacts_aux_closure (deriv T'.pl.ψ) _ w (1 / 50) hms_lt
        (hcont.mono (Icc_subset_Icc ht0D.le le_rfl))
        (fun x hx ↦ (hdM hms_lt.le x hx).trans (by
          have := hSb x ⟨ht0D.trans hx.1, hx.2⟩; linarith))
    exact (h2 u ⟨hgt.le, hu.2⟩).trans (by norm_num)

/-- The burn-in amplitude of the child is within `6.4·10⁻³` of `Aflat k` in relative terms, for the
tower and for the run, and the child node rate is `√(κc Aflat4 (k + 1))`. -/
theorem theoremHR_chain_at_aux_af4
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hcar : StageCarried Cn T T' k t₁) :
    |T.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3 ∧
        |T'.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3 ∧
      (T'.nbg (k + 1) t₁).sigma κc = Real.sqrt (κc * T.pl.Aflat4 (k + 1)) := by
  obtain ⟨hAeq, -, hup, hlo, hA4eq⟩ :=
    theoremHR_chain_at_aux_nbgA4 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext hD c T' t₁ hrun hB' hcar
  have hAk : 0 < T.pl.Aflat k := hD.state.1.Aflat_pos k le_rfl
  rw [hAeq] at hup hlo
  have h1 : |T.pl.Aflat4 (k + 1) / T.pl.Aflat k - 1| ≤ 6.4e-3 := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hAk]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hAk]; linarith
  refine ⟨h1, by rw [hA4eq]; exact h1, ?_⟩
  change Real.sqrt (κc * (T'.nbg (k + 1) t₁).Aflat) = _
  rw [hAeq]

/-- The four smallness conditions of a ring chain step that depend on the current time `ts`. -/
structure ChainAtTimeHyps (Cn Cε : ℝ → ℝ) (k : ℕ) (T' : TowerData g κc Pr) (ts : ℝ) : Prop where
  /-- Once the manoeuvre of stage `k + 1` has started (`manStart (k + 1) ≤ ts`),
  `P_k² N_k^(-2+2β_k) + P_{k+1}² N_{k+1}^(-2+2β_{k+1}) ≤ 10⁻¹⁴ ψ₀(k + 1) ϖ_S(k)`, where `P_j` is
  the gauge `gaugeL Cn j`. -/
  hthrM : T'.pl.manStart (k + 1) ≤ ts →
    T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) ≤
    1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k
  /-- For each layer `1 ≤ m ≤ k`, with `ℓ = ts - tIn_m`, `q_j = P_j² N_j^(-2+2β_j)` and
  `ε_J = epsJRing Cε`, the product
  `(ℓ (ε_J(m-1) σ_{m-1} + q_{m-1} + q_m) + DmuR m ts) (2 + 3 (ℓ (1 + 6.7 σ_{m-1} + q_m) + 10⁻⁷))`
  is at most `2·10⁻³`; the term `q_{m-1}` is absent for `m = 1` and uses `max P_{m-1} 0` for
  `m ≥ 2`. -/
  hlinH2R : (1 ≤ k →
    ((ts - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
        T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) +
          DmuR Cn T' 1 ts) *
      (2 + 3 * ((ts - T'.pl.tIn 1) * (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
        (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
    ∀ m, 2 ≤ m → m ≤ k →
    ((ts - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
        (max (T'.gaugeL Cn (m - 1)) 0 *
          (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
          T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
            DmuR Cn T' m ts) *
      (2 + 3 * ((ts - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
        T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3
  /-- For each layer `1 ≤ m ≤ k`, `P_m² N_m^(-2+2β_m) (ts - tIn_m) ≤ 10⁻⁵`. -/
  hoffH2 : ∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
    (ts - T'.pl.tIn m) ≤ 1e-5
  /-- If `1 ≤ k`, `P_1² N_1^(-2+2β_1) (ts - t_1) ≤ 5·10⁻⁸ ψ₀(1)`, and for `1 ≤ m` with
  `m + 1 ≤ k`, `(q_m + q_{m+1}) (ts - t_{m+1}) ≤ 5·10⁻⁸ ψ₀(m + 1)`, where
  `q_j = P_j² N_j^(-2+2β_j)`. -/
  hoffAng : (1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
    (ts - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
    ∀ m, 1 ≤ m → m + 1 ≤ k →
    (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
      T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (ts -
        T'.pl.t (m + 1)) ≤
    5e-8 * T'.pl.psi0 (m + 1)

/-- The records at every carried time `w ≤ ts`: from the chain hypotheses and the stage conditions,
the stage records, the growing node bound `LnodeGrow Cd`, the class facts and the size rows with
letter `Cn` hold at `w`. -/
theorem theoremHR_chain_at_aux_recordsAt (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts ρ LO LI μB : ℝ)
    (hchain : ChainAtHyps K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ ρ LO LI μB)
    (htime : ChainAtTimeHyps Cn Cε k T' ts) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hpark : Tower.StageCond T.pl T'.pl k (T.pl.t k) ∧ StageCarried Cn T T' k (T.pl.t k) ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) ∧
      T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k))
    (gposOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u)
    (gcapOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w,
      T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤ 32 * (T'.pl.P (k + 1)).thetaPark)
    (hψwin : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100)
    (hk1 : 1 ≤ k)
    (ht0 : 0 ≤ T.pl.t k) (htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k)
    (hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1)
    (hεT0 : 0 ≤ T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
      (-2 + 9 / 4 * (T'.pl.P k).β))
    (hεN0 : 0 ≤ 2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
      T'.pl.sigmaFlat k +
      16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β))
    (hStS : ∀ w ∈ Icc (T.pl.t k) t₁,
      (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (w - T.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2)
    (hSnS : ∀ w ∈ Icc (T.pl.t k) t₁,
      (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) *
      (w - T.pl.t k) * (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16)
    (heraS : ∀ w ∈ Icc (T.pl.t k) t₁, w - T.pl.t k ≤ T.pl.varsigma k)
    (helS : ∀ w ∈ Icc (T.pl.t k) ts, T'.pl.manStart (k + 1) ≤ w →
      (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (pre : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k w ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k w ∧
      StageJets Cε T' k w ∧ Tower.StageH2 T'.pl k w ∧
      (∀ m, 1 ≤ m → m ≤ k → (m < k ∨ w = T.pl.t k) → T'.Lnode En m (T'.pl.tIn m) w) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ w = T.pl.t k) → T'.Ljets En m (T'.pl.tIn m) w) ∧
      T'.Lnode0 Cn 0 w ∧ T'.LjetsBase En 0 w ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w))
    (preRows : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u)
    (mkCtx : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b
        T T' k βnext Λnext aPrevNext c t₁ w k)
    (drives : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) →
      Tower.StageCond T.pl T'.pl k w →
      min w (T'.pl.manStart (k + 1)) - T.pl.t k ≤ 0.96 / T.pl.sigmaFlat (k - 1) ∧
      (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), 0 <
        inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u)) ∧
      (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))),
        -1.4e-5 ≤ Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
        Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634) ∧
      (T'.pl.manStart (k + 1) ≤ w → T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
        Real.exp 0.0064 * T.pl.Aflat k))
    (hΩcont : ContinuousOn (T'.pl.Omega k) (Icc (T.pl.t k) t₁))
    (omegaWin : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) →
      Tower.StageCond T.pl T'.pl k w →
      ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (driveAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      Tower.StageDrive T.pl T'.pl k w ∧
      (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁))
    (leverAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      T'.pl.manStart (k + 1) ≤ w → ∀ u ∈ Ioo (T.pl.t k) w, HasDerivAt (T'.pl.Omega k)
        (κc * T'.pl.Agrad k u * Real.sin (T'.pl.tauTilt k u) *
          ((T'.nbg k u).kappaC u / (κc * T'.conjFactor k u))) u) :
    ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) w ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k w ∧
        (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w) := by
  obtain ⟨hD, hNR, hrun, hB', hreg, hlam, hpa, hcwtOld, hlen, hgrowOf, -, hmuS_of, -, -, -, hhalf,
      hhalfExc, henf, hthrEn, hthrCd, hlogN4,
    hCrCn, hCr, hthrCn, -, -, -, -, -, hexc_of, hclock_of, hLO0, hLI0, hLO, hLI, hΩolder_of, hΛk_of,
      _, _, hvlip_of, hxiT_of, hT12_of,
    hT3_of, hstretch_of, hψmono, hγ, hlife, hthrvlR, hvlCR, hcoreCn, hstJ, _, hfanAng_of, -, -, -,
      -, -, -, -, -, hthrκ, hthrκP, hμthrP,
    -, -, hthrNnr, hthrNnrAbs, hslackCε, hslackCn, hσw_of, -, hphase0, hbase0_of, -, -, -, -,
      -⟩ := id hchain
  obtain ⟨-, -, -, -⟩ := id htime
  intro w hw hcarW hcondW
  have hwI : w ∈ Icc (T.pl.t k) t₁ := ⟨hw.1, hw.2.trans hts.2⟩
  have hcarw := hcarW w ⟨hw.1, le_rfl⟩
  have hcarB : ∀ u ∈ Icc (T.pl.t k) w, ∀ s ∈ Icc (T.pl.t k) u, StageCarried Cn T T' k s :=
    fun u hu s hs ↦ hcarW s ⟨hs.1, hs.2.trans hu.2⟩
  have PR := preRows w hw hcarW
  obtain ⟨hmargin, hlevelW, hybandW, hexit⟩ :=
    drives w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩)
  have hdriveI : ∀ s ∈ Icc (T.pl.t k) w, Tower.StageDrive T.pl T'.pl k s := fun s hs ↦
    (driveAt s ⟨hs.1, hs.2.trans hw.2⟩ (hcarB s hs) (fun s' hs' ↦
      hcondW s' ⟨hs'.1, hs'.2.trans hs.2⟩)).1
  rcases eq_or_lt_of_le hw.1 with heq | htkw
  · subst heq
    obtain ⟨_, _, hclassP, _, hLgC⟩ := hpark
    have hP := pre (T.pl.t k) hw hcarW
    exact ⟨⟨hcondW _ ⟨le_rfl, le_rfl⟩, hdriveI _ ⟨le_rfl, le_rfl⟩, hP.1, hP.2.1, hP.2.2.1,
      fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _), hmargin, hexit⟩, hLgC,
        hclassP, hP.2.2.2.2.2.2.2.2⟩
  · have GR := hgrowOf w hwI htkw hcarW PR (gposOf w hw) (gcapOf w hw)
    have hdm := (driveAt w hw hcarW hcondW).2
    have hclassW : TowerEstimates.TowerData.ClassFacts T'.pl k w :=
      classFactsRing_of_run (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (ts := w) (hts := hwI) (helapsed := helS w hw)
        (hexc := hexc_of w hwI (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩)
          (fun hms ↦ haman (hms.trans hw.2)) hdm)
        (hclock := hclock_of w hwI hcarW PR (fun hms ↦ haman (hms.trans hw.2))
          (omegaWin w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩))
            (hΩcont.mono (Icc_subset_Icc_right hwI.2))
          (fun u hu ↦
            ((kappaC_close_at (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
              (hB' := hB') (hreg := hreg)
            (w := w) (hw := hwI) (hcar := hcarW) (hpre := PR) (hmuS := hmuS_of w hwI htkw hcarW PR)
            (hthrκ := hthrκ)) u hu).1)
          (leverAt w hw hcarW hcondW) hdm) (hwin := hcarw.1.2.2.2.2.2.1)
        (hψ1 := fun t' ht' ↦ hψ1 t' ⟨ht0.trans ht'.1, ht'.2.trans hw.2⟩)
    have hconjC : ContinuousOn (T'.conjFactor k) (Icc (T.pl.t k) w) := by
      have h := (manR_laws_aux_smoothK T' k t₁ (hreg.nodes k (by omega)) (hreg.nodesOK k (by omega))
        (hreg.site.mono (Icc_subset_Icc_left (hreg.tIn_nonneg k (by omega)))) hreg.gamBar
        (fun i hi ↦ (hreg.thL i (by omega)).mono
          (Set.prod_mono (Icc_subset_Icc_left (hreg.tIn_mono i k hi.le (by omega))) Subset.rfl))).1
      exact h.continuousOn.mono (Icc_subset_Icc (htin k (by omega)) hwI.2)
    have hnrW : ∀ u ∈ Icc (T.pl.t k) w, ∀ v : R2,
        |inner ℝ (Tower.unitVec (T'.pl.xi k u))
          ((fderiv ℝ (T'.pl.uL k u) 0 -
            (T'.conjFactor k u * T'.pl.Omega k u) •
              ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k u)))
                (perp (Tower.unitVec (T'.pl.xi k u)))) v)| ≤
        2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
            T'.pl.sigmaFlat k * ‖v‖ := by
      have hPs := pre w hw hcarW
      have hN : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
      have hσ : 0 ≤ T'.pl.sigmaFlat k := Real.sqrt_nonneg _
      have heq : T'.epsJRing Cε k = T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k := by
        unfold Tower.TowerData.epsJRing; rw [ite_eq_right (by omega)]
      have h1 : T'.epsJRing Cε k ≤ T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.pl.N k ^
          ((T'.pl.P k).β / 4) := by
        rw [heq]; exact mul_le_mul_of_nonneg_left hslackCε (Real.rpow_nonneg hN.le _)
      have h2 : T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.pl.N k ^ ((T'.pl.P k).β / 4) *
          T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) =
          T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) := by
        rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 1; ring
      have hmain : T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) ≤
          2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN.le (-(1 - 6 * (T'.pl.P k).β)))
        rw [h2] at h3
        have h4 : 0 ≤ T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) :=
          Real.rpow_nonneg hN.le _
        linarith
      intro u hu v
      have h := (pdeR_leverNormalRow (h := mkCtx w hw hcarW) (hk := hk1)
        (hkout := ⟨(hPs.1 k hk1 le_rfl).1, hPs.2.1 k hk1 le_rfl⟩)
        (hthrNnr := hthrNnr) (hthrNnrAbs := ⟨hthrNnrAbs.1, hslackCn⟩)) u hu v
      simp only [Tower.unitVec, one_div]
      exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmain hσ) (norm_nonneg v))
    have hψnext := chainAt_psi0_next_inv_le (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hlam := hlam) (hpa := hpa) (hCr := hCr)
      (hγ := hγ) (hk1 := hk1)
    obtain ⟨hPDE, hSZ, hJT, hND, -, hLgC, hSzCn⟩ := chainR_pde (hD := hD) (hNR := hNR) (c := c)
        (T' := T') (t₁ := t₁) (hrun := hrun) (hB' := hB')
      (hlam := hlam) (hcwtOld := fun m h1 hm u hu ↦ hcwtOld m h1 hm u ⟨hu.1, hu.2.trans hwI.2⟩)
        (hlen := hlen) (ts := w) (hts := ⟨htkw, hwI.2⟩)
      (hgrow := fun s hs ↦ hgrowOf s ⟨hs.1.le, hs.2.trans hwI.2⟩ hs.1 (hcarB s ⟨hs.1.le, hs.2⟩)
        (preRows s ⟨hs.1.le, hs.2.trans hw.2⟩ (hcarB s ⟨hs.1.le, hs.2⟩))
          (gposOf s ⟨hs.1.le, hs.2.trans hw.2⟩) (gcapOf s ⟨hs.1.le, hs.2.trans hw.2⟩))
      (hbase0 := hbase0_of w hwI hcarW)
      (εT := T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β))
      (εN := 2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) *
        T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β))
      (LO := LO) (LI := LI) (hεT0 := hεT0) (hεN0 := hεN0) (hLO0 := hLO0) (hLI0 := hLI0)
      (hxiT := hxiT_of w hwI hcarW PR htkw w ⟨hw.1, le_rfl⟩)
        (hT12 := hT12_of w hwI hcarW PR hnrW w ⟨hw.1, le_rfl⟩)
      (hSt := hStS w hwI) (hΩolder := hΩolder_of w hwI hcarW PR)
      (hΛk := hΛk_of w hwI hcarW PR hclassW
        (omegaWin w hw (fun s hs ↦ hcarW s ⟨hs.1, hs.2.le⟩) (hcondW w ⟨hw.1, le_rfl⟩))
        (hΩcont.mono (Icc_subset_Icc le_rfl hwI.2)) hconjC)
      (hLO := hLO) (hLI := hLI) (hSn := hSnS w hwI)
      (hT3 := hT3_of w hwI hcarW PR) (hSW := hstretch_of w hwI hcarW PR) (hψmono := hψmono)
        (hera := heraS w hwI)
      (hfanAng := hfanAng_of w hwI hcarW PR) (hσw := hσw_of w hwI hcarW PR htkw GR) (hreg := hreg)
      (hψwin := hψwin) (hstJ := hstJ) (hthrκP := hthrκP) (hμthrP := hμthrP)
      (hψ1 := fun v hv ↦ hψ1 v ⟨hv.1, hv.2.trans hw.2⟩)
      (hψnext := hψnext) (hγ := hγ) (hlife := hlife w hwI) (hthrvlR := hthrvlR) (hvlCR := hvlCR)
        (hcoreCn := hcoreCn) (hphase0 := hphase0) (hvlip := hvlip_of w hwI hcarW PR htkw GR)
        (helapsed := helS w hw) (hhalf := hhalf) (hhalfExc := hhalfExc) (henf := henf)
        (hthrEn := hthrEn) (hthrCd := hthrCd) (hlogN4 := hlogN4) (hCrCn := hCrCn) (hthrCn := hthrCn)
        (hcar := hcarW)
    have hrecW : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w :=
      ⟨hcondW w ⟨hw.1, le_rfl⟩, hdriveI w ⟨hw.1, le_rfl⟩, hPDE, hSZ, hJT, fun _ ↦
        hND, fun _ ↦ GR, hmargin, hexit⟩
    exact ⟨hrecW, hLgC, hclassW, hSzCn⟩

set_option maxHeartbeats 1000000 in
-- 569090 heartbeats: 19 `norm_num`, 17 `linarith`, 10 `omega`; 408-line proof, 204-line statement
/-- The bulk of the chain step: the records, the carried facts, the Theorem R inputs, the exit and
window facts, the dressed manoeuvre, the child growth bounds and the buoyancy bounds hold at `ts`,
and the carried facts with the clause `GwClause` extend to `[ts, ts + ε)`. -/
theorem theoremHR_chain_at_aux_tail (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (t₁ ts ρ LO LI μB AM : ℝ)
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
    (hweak : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s ∧ GwClause T T' k Λnext s)
    (gposOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u)
    (gcapOf : ∀ w ∈ Icc (T.pl.t k) ts, ∀ u ∈ Icc (T.pl.t k) w,
      T'.pl.growth (k + 1) u * (T'.pl.P (k + 1)).thetaSeed ≤ 32 * (T'.pl.P (k + 1)).thetaPark)
    (hψ800 : T'.pl.psi0 (k + 1) ≤ 1 / 800) (hG1 : T'.pl.growth (k + 1) (T.pl.t k) = 1)
    (hΛ0 : 0 ≤ Λnext)
    (hexcPre : ∀ u ∈ Icc 0 (T.pl.t k), T'.dTot 0 u ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (excLetter En) 1)
    (hμall : ∀ s ∈ Icc (T.pl.t k) ts,
      ContinuousOn (T'.nbg (k + 1) s).mu (Icc (T'.nbg (k + 1) s).tIn (T'.nbg (k + 1) s).τ))
    (winG4At : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) → T'.pl.manStart (k + 1) ≤ w →
      ∀ u ∈ Icc (T.pl.t k) (T'.pl.manStart (k + 1)),
        1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
          1.44 * T'.pl.growth (k + 1) u)
    (winPreT : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) → T.pl.t k < w →
      w < T'.pl.manStart (k + 1) →
        (0.9967 * T'.pl.sigmaFlat k ≤ (T'.nbg (k + 1) w).sigma κc ∧ (T'.nbg (k + 1) w).sigma κc ≤
          1.0032 * T'.pl.sigmaFlat k) ∧
        (∀ R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) w),
          T'.IsKinOnRing (k + 1) w R →
          (ContinuousOn R.ac (Icc (T'.nbg (k + 1) w).tIn (T'.nbg (k + 1) w).τ) ∧
            ContinuousOn R.bc (Icc (T'.nbg (k + 1) w).tIn (T'.nbg (k + 1) w).τ)) ∧
          ∀ u ∈ Icc (T.pl.t k) w, 0 < R.ac u ∧ R.ac u ≤ 1.32 ∧ 0 < R.bc u ∧
            (u ≤ T.pl.t k + 2 / (T'.nbg (k + 1) w).sigma κc → R.ac u ≤ 3 / 2 ∧ |R.bc u| ≤ 3 / 2)) ∧
        (∀ u ∈ Icc (T.pl.t k) w,
          T'.pl.whatD (k + 1) u ≤ (0.32 / T'.pl.psi0 (k + 1)) * T'.pl.growth (k + 1) u ∧
          (T.pl.t k + 2 / (T'.nbg (k + 1) w).sigma κc ≤ u → 0.619 * T'.pl.growth (k + 1) u ≤
            T'.pl.whatD (k + 1) u)) ∧
        (∀ u ∈ Icc (T.pl.t k) w,
          1 ≤ T'.pl.growth (k + 1) u ∧ 0 ≤ T'.pl.whatD (k + 1) u ∧ T'.pl.whatD (k + 1) u ≤
            1.44 * T'.pl.growth (k + 1) u))
    (hk1 : 1 ≤ k) (hkms : T.pl.t k < T'.pl.manStart (k + 1))
    (hprop : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Phi m p.1 p.2)
        (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.pl.Rhat m p.1 p.2)
        (Icc (T'.pl.tIn m) t₁ ×ˢ Icc (T'.pl.tIn m) t₁) ∧
      (∀ s ∈ Icc (T'.pl.tIn m) t₁, ∀ t' ∈ Icc (T'.pl.tIn m) t₁,
        IsUnit (T'.pl.Phi m s (T'.pl.tIn m)) ∧
        T'.pl.Phi m t' s = (T'.pl.Phi m t' (T'.pl.tIn m)).comp
          (Ring.inverse (T'.pl.Phi m s (T'.pl.tIn m))) ∧
        IsUnit (T'.pl.Rhat m s (T'.pl.tIn m)) ∧
        T'.pl.Rhat m t' s = (T'.pl.Rhat m t' (T'.pl.tIn m)).comp
          (Ring.inverse (T'.pl.Rhat m s (T'.pl.tIn m)))))
    (htk' : T'.pl.t k = T.pl.t k) (ht0 : 0 ≤ T.pl.t k)
    (htin : ∀ m, m ≤ k + 1 → T'.pl.tIn m ≤ T.pl.t k)
    (hkinT : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∃ R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m t₁), T'.IsKinOnRing m t₁ R)
    (hψ0pos : 0 < T'.pl.psi0 (k + 1))
    (hgposG : ∀ (G : ℝ → ℝ) j, 1 ≤ j → j ≤ k + 1 → 0 < T'.gaugeL G j)
    (hσk1 : 1 ≤ k → 0 < T.pl.sigmaFlat (k - 1))
    (hrunS : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext ts) (hregS : T'.RunRegular k ts)
    (hψ1 : ∀ v ∈ Icc 0 ts, |deriv T'.pl.ψ v| ≤ 1)
    (helS : ∀ w ∈ Icc (T.pl.t k) ts, T'.pl.manStart (k + 1) ≤ w →
      (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hovS : ∀ w, w ≤ ts → ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv →
      T'.pl.slow k w ≤ sv + c.D + 1 / 20)
    (pre : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k w ∧
      StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k w ∧
      StageJets Cε T' k w ∧ Tower.StageH2 T'.pl k w ∧
      (∀ m, 1 ≤ m → m ≤ k → (m < k ∨ w = T.pl.t k) → T'.Lnode En m (T'.pl.tIn m) w) ∧
      (∀ m, 1 ≤ m → m ≤ k + 1 → (m ≤ k ∨ w = T.pl.t k) → T'.Ljets En m (T'.pl.tIn m) w) ∧
      T'.Lnode0 Cn 0 w ∧ T'.LjetsBase En 0 w ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w))
    (preRows : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u)
    (mkCtx : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow
        (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b
        T T' k βnext Λnext aPrevNext c t₁ w k)
    (hexcL1 : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Ico (T.pl.t k) w, StageCarried Cn T T' k s) →
      Tower.StageCond T.pl T'.pl k w →
      ∀ t' ∈ Icc (T.pl.t k) w, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
        (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (hAM_def : AM = T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)))
    (hH2strict_of :
      ∀ w ∈ Icc (T.pl.t k) t₁,
        T.pl.t k < w →
        (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
        (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
          StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
          Tower.StageH2 T'.pl k u) →
        (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁) →
        (T'.pl.manStart (k + 1) ≤ w →
          (0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
            0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
            |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
                (T'.pl.manStart (k + 1)) - Real.sqrt 2| ≤ 1 / 50 ∧
            T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
                Real.exp 0.0064 * T.pl.Aflat k ∧
            T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
                (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2)) ∧
          (w - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8) →
        (∀ u ∈ Icc (T.pl.t k) w, T'.pl.manStart (k + 1) ≤ u → T'.pl.childC k u ≤ 7) →
        (∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 ∧
                T'.pl.Omega k u = 0 ∧ T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
          0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
                -1 ≤ T'.pl.childZ k u ∧
          T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001) →
        (∀ u ∈ Ioc (T.pl.t k) w,
          ‖(T'.nbg (k + 1) u).D u - (T'.nbg k u).D u - fderiv ℝ (T'.pl.uL k u) 0‖ ≤ AM ∧
          ‖(T'.nbg k u).D u - T'.pl.Dlt k u‖ ≤ AM ∧
          (|Tower.tr2 ((T'.nbg k u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
                |Tower.tr2 ((T'.nbg (k + 1) u).D u)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
          AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) →
        (∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k,
                |T'.conjFactor j u * T'.pl.Omega j u|) * (w - T.pl.t k) ≤ LO) →
        (StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w ∧
                T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) w ∧
          TowerEstimates.TowerData.ClassFacts T'.pl k w ∧
                (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w)) →
        (∀ u ∈ Icc (T'.pl.tIn (k + 1)) w, ‖T'.pl.Phi (k + 1) u w‖ < 10 / T'.pl.psi0 (k + 1) ∧
                ‖T'.pl.Phi (k + 1) w u‖ < 10 / T'.pl.psi0 (k + 1)) ∧
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < ‖T'.pl.xi (k + 1) w‖ ∧ ‖T'.pl.xi (k + 1) w‖ <
                6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1))
    (residuesM : ∀ w ∈ Icc (T.pl.t k) ts, T.pl.t k < w →
                (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      ‖(T'.nbg (k + 1) w).D w - (T'.nbg k w).D w - fderiv ℝ (T'.pl.uL k w) 0‖ ≤ AM ∧
      ‖(T'.nbg k w).D w - T'.pl.Dlt k w‖ ≤ AM ∧
      (|Tower.tr2 ((T'.nbg k w).D w)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1) ∧
                |Tower.tr2 ((T'.nbg (k + 1) w).D w)| ≤ 1e-8 * T.pl.sigmaFlat (k - 1)) ∧
      AM ≤ 1e-8 * T.pl.sigmaFlat (k - 1))
    (winF : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      ∀ u ∈ Icc (T.pl.t k) (min w (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0 ∧
                T'.pl.Omega k u = 0 ∧ T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧
        0 < T'.pl.xiN k u 1 ∧ 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u) ∧
                -1 ≤ T'.pl.childZ k u ∧
        T'.pl.childZ k u ≤ 1 ∧ 0.993 ≤ T'.pl.khat k u ∧ T'.pl.khat k u ≤ 1.0001)
    (boxAtW : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) → T'.pl.manStart (k + 1) ≤ w →
      0 < T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
                0 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) ∧
      |T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))
          - Real.sqrt 2| ≤ 1 / 50 ∧
      T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧ T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
          Real.exp 0.0064 * T.pl.Aflat k ∧
      T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ∈
        Icc (0 : ℝ) (3 / 2))
    (driveAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      Tower.StageDrive T.pl T'.pl k w ∧
          (T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁))
    (winRowsAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) → StageWindowRing T k T' w)
    (recordsAt : ∀ w ∈ Icc (T.pl.t k) ts, (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ s ∈ Icc (T.pl.t k) w, Tower.StageCond T.pl T'.pl k s) →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k w ∧
          T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) w ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k w ∧
          (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m w))
    (exitAt : (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) →
          (∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s) →
      StageExitRing T k T' ts) :
    (∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s) →
          (∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s) →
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
      (T'.pl.manStart (k + 1) ≤ ts → ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤
          0.0015 ∧ |T'.pl.realEps2 k s'| ≤ 0.0015 ∧
        |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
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
  obtain ⟨hD, hNR, hrun, hB', hreg, hlam, -, -, _, hgrowOf, hgrowOfCn, hmuS_of, hH1strict_of,
      hGexp_of, hcapG_of, hhalf, hhalfExc, henf,
    hthrEn, hthrCd, hlogN4, -, -, -, _, _, hf1, hL0core, hL0room, -, -, -, -, -, -, hΩolder_of, -,
      -, -, -, -, -, -, -, -, -, hlife, -, -,
    -, -, -, -, -, hcontG, hcontXi, -, -, -, hthrM', hthrConj, hthrκ, -, -, hthrNcr, hthrNcrAbs,
      hthrNnr, hthrNnrAbs, hslackCε, hslackCn, -,
    hspeed0, hphase0, -, habsNew, hmuDiff_of, hhess_of, hhessC_of, hhessPar_of⟩ := id hchain
  obtain ⟨hthrM, hlinH2R, hoffH2, hoffAng⟩ := id htime
  intro hcarI hcondI
  have hcarT := hcarI ts ⟨hts.1, le_rfl⟩
  have hrecI : ∀ s ∈ Icc (T.pl.t k) ts,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s := fun s hs ↦
    ⟨(recordsAt s hs (fun s' hs' ↦ hcarI s' ⟨hs'.1, hs'.2.trans hs.2⟩) (fun s' hs' ↦
      hcondI s' ⟨hs'.1, hs'.2.trans hs.2⟩)).1, hcarI s hs⟩
  obtain ⟨hrecT, hLgCT, hclassT, hSzCnT⟩ := recordsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI
  have hexitR := exitAt hcarI hcondI
  have hdmT := (driveAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI).2
  have hboxT : T'.pl.manStart (k + 1) ≤ ts → ∀ s' ∈ Icc 0 (T'.pl.slow k ts), |T'.pl.realEps1 k s'| ≤
      0.0015 ∧ |T'.pl.realEps2 k s'| ≤ 0.0015 ∧
      |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧ |T'.pl.realEta k s'| ≤
          1e-10 := fun hms ↦ by
    have htsI : ts ∈ Icc (T.pl.t k) ts := ⟨hts.1, le_rfl⟩
    have htkT : T.pl.t k < ts := hkms.trans_le hms
    have PR := preRows ts htsI hcarI
    have GR : ∀ s ∈ Ioc (T.pl.t k) ts,
        (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s :=
      fun s hs ↦
      hgrowOf s ⟨hs.1.le, hs.2.trans hts.2⟩ hs.1 (fun u hu ↦ hcarI u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ PR u ⟨hu.1, hu.2.trans hs.2⟩)
        (gposOf s ⟨hs.1.le, hs.2⟩) (gcapOf s ⟨hs.1.le, hs.2⟩)
    exact realisedBox_of_dressedManoeuvreRing (hD := hD) (c := c) (T' := T') (t₁ := t₁)
        (hrun := hrun) (hB' := hB') (hreg := hreg)
      (ts := ts) (hts := hts) (htk := htkT)
      (helapsed := helS ts htsI) (hov := fun sv hx ↦ hovS ts le_rfl sv hx)
      (hrec := fun s hs ↦ ⟨hcondI s hs, (PR s hs).1, (PR s hs).2.2.1⟩)
      (hcar := hcarI) (hgrow := GR) (hms := hms) (haman := haman)
      (hexc := hexcL1 ts ⟨hts.1, le_rfl⟩ (fun s hs ↦ hcarI s ⟨hs.1, hs.2.le⟩) (hcondI ts htsI))
      (δE := 1e-8 * T.pl.sigmaFlat (k - 1)) (δM := AM)
      (hδM := ⟨le_of_eq hAM_def.symm, (residuesM ts htsI htkT hcarI).2.2.2,
        hAM_def ▸ hthrM hms, hAM_def ▸ hthrM'⟩)
      (hEsep := fun u hu ↦
        (residuesM u ⟨hu.1.le, hu.2⟩ hu.1 (fun s hs ↦ hcarI s ⟨hs.1, hs.2.trans hu.2⟩)).1)
      (hEk := fun u hu ↦
        (residuesM u ⟨hu.1.le, hu.2⟩ hu.1 (fun s hs ↦ hcarI s ⟨hs.1, hs.2.trans hu.2⟩)).2.1)
      (hhessΓ := fun m' hm' u hu x hx ↦ by
        rcases hm' with h | h
        · rw [h] at hx ⊢; exact (hhess_of ts hts hcarI (preRows ts ⟨hts.1, le_rfl⟩ hcarI) k hk1
              le_rfl u ⟨(htin k (by omega)).trans hu.1.le, hu.2⟩ x hx).1
        · rw [h] at hx ⊢; exact hhessC_of ts hts hcarI (preRows ts ⟨hts.1, le_rfl⟩ hcarI) htkT
              (GR ts ⟨htkT, le_rfl⟩) u ⟨hu.1.le, hu.2⟩ x hx)
      (hκC := kappaC_close_at (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
              (hB' := hB') (hreg := hreg)
        (w := ts) (hw := hts) (hcar := hcarI) (hpre := PR) (hmuS := hmuS_of ts hts htkT hcarI PR)
              (hthrκ := hthrκ))
      (hcross := fun s hs ↦ by
        have hsI : s ∈ Icc (T.pl.t k) ts := ⟨hs.1.le, hs.2⟩
        have hcarS : ∀ u ∈ Icc (T.pl.t k) s, StageCarried Cn T T' k u :=
          fun u hu ↦ hcarI u ⟨hu.1, hu.2.trans hs.2⟩
        have hPs := pre s hsI hcarS
        exact pdeR_leverCross (h := mkCtx s hsI hcarS) (hk := hk1)
          (hkout := ⟨(hPs.1 k hk1 le_rfl).1, hPs.2.1 k hk1 le_rfl⟩)
          (hthrNcr := hthrNcr) (hthrNcrAbs := ⟨hthrNcrAbs.1, hslackCn⟩))
      (hthrConj := hthrConj)
      (hwinF := fun s hs ↦ (winF ts htsI hcarI hcondI) s hs)
      (hdmAll := fun U hU ↦
            (driveAt U ⟨hkms.le.trans hU.1, hU.2⟩ (fun s hs ↦ hcarI s ⟨hs.1, hs.2.trans hU.2⟩)
        (fun s hs ↦ hcondI s ⟨hs.1, hs.2.trans hU.2⟩)).2 hU.1)
  have hcoreNew' : ∀ u ∈ Icc (T.pl.t k) ts, ‖T'.nodeRel (k + 1) u‖ ≤ g.R₀ / 10 := fun u hu ↦
    (((hcarI u hu).2.2.1 u ⟨(htin (k + 1) le_rfl).trans hu.1, le_rfl⟩).trans habsNew)
  have hEnCn1 : 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (speedLetter En) 1 ^ 2 ≤
      16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 := by
    have hβ : 0 < (T'.pl.P 1).β ∧ (T'.pl.P 1).β ≤ 1 / 80 := ⟨(T'.pl.P 1).β_pos, (T'.pl.P 1).β_le⟩
    have hEn : 0 ≤ En (T'.pl.P 1).β := by
      have h1 := hD.cg _ hβ.1 hβ.2
      have h2 := (hD.cd _ hβ.1 hβ.2).1
      have h3 := (hD.cd _ hβ.1 hβ.2).2
      have h8 : (0 : ℝ) < 8 / (T'.pl.P 1).β := div_pos (by norm_num) hβ.1
      linarith
    have hl4 := hlogN4 1 le_rfl (by omega)
    have hsp : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL (excLetter En) 1 := by
      change (T'.pl.P 1).gauge (speedLetter En (T'.pl.P 1).β) ≤
          (T'.pl.P 1).gauge (excLetter En (T'.pl.P 1).β)
      unfold LayerParams.gauge speedLetter excLetter
      have hN1 : T'.pl.N 1 = (T'.pl.P 1).N := by simp [Tower.TowerData.N]
      rw [← hN1]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hexc := hhalfExc
    have hpos := (hgposG Cn 1 le_rfl (by omega)).le
    have hsp' : T'.gaugeL (speedLetter En) 1 ≤ T'.gaugeL Cn 1 :=
      hsp.trans (hexc.trans (by linarith))
    have h0 : 0 ≤ T'.gaugeL (speedLetter En) 1 := (hgposG (speedLetter En) 1 le_rfl (by omega)).le
    have h3 : 0 ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) :=
      mul_nonneg (by norm_num) (Real.rpow_pos_of_pos
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl 1) _).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hsp' 2) h3
  have hspeed' : ∀ u ∈ Icc 0 ts, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) *
      T'.gaugeL Cn 1 ^ 2 := by
    intro u hu
    rcases le_or_gt u (T.pl.t k) with h | h
    · exact (hspeed0 u ⟨hu.1, h⟩).trans hEnCn1
    · exact hcarT.2.2.2.2.2.2.2.1 u ⟨by rw [htk']; exact h.le, hu.2⟩
  obtain ⟨C, εring, H⟩ := rInputsRing_at_ofPDE K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k
      βnext Λnext aPrevNext c ts
    hD hrunS hB' hregS haman hrecI hclassT hcoreNew' hlinH2R
      (hmuDiff_of ts hts hrecI) hoffH2 hoffAng
    (hhess_of ts hts hcarI (preRows ts ⟨hts.1, le_rfl⟩ hcarI))
    (hhessPar_of ts hts hcarI (preRows ts ⟨hts.1, le_rfl⟩ hcarI)) hspeed'
  have hgrowCnT : T.pl.t k < ts → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k ts :=
    fun h0 ↦ by
    exact hgrowOfCn ts hts h0 hcarI (preRows ts ⟨hts.1, le_rfl⟩ hcarI) (gposOf ts ⟨hts.1, le_rfl⟩)
        (gcapOf ts ⟨hts.1, le_rfl⟩)
  have hslow4 : T'.pl.manStart (k + 1) ≤ ts → T'.pl.slow k ts ≤ 4 := by
    intro hms
    obtain ⟨-, -, -, -, -, -, -, -, -, hlay, -, -, -, -, -, -⟩ :=
      chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
        aPrevNext c T' t₁ ts hD hrun hts
    have hκ : 0 < κc := hD.kpos
    have hAflat : 0 < T'.pl.Aflat k := (hlay k le_rfl).1
    have hAfk : T'.pl.Aflat k = T.pl.Aflat k := (hlay k le_rfl).2.1
    have hAms : T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤ Real.exp 0.0064 * T.pl.Aflat k :=
      (hexitR.2.2.1 hms).2.2.2.2.2.2.1
    have hσm_le : Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
        Real.exp 0.0032 * T'.pl.sigmaFlat k := by
      have h1 : κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
          Real.exp 0.0064 * (κc * T'.pl.Aflat k) := by rw [hAfk]; nlinarith [hAms, hκ]
      calc Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤
            Real.sqrt (Real.exp 0.0064 * (κc * T'.pl.Aflat k)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (Real.exp 0.0064) * T'.pl.sigmaFlat k := by
          rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
        _ = Real.exp 0.0032 * T'.pl.sigmaFlat k := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
    have hel := helS ts ⟨hts.1, le_rfl⟩ hms
    have hdt : 0 ≤ ts - T'.pl.manStart (k + 1) := by linarith
    have hσk_pos : 0 < T'.pl.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hAflat)
    have he : Real.exp 0.0032 ≤ 1.0033 := by cega
    have hslow_eq : T'.pl.slow k ts = T'.pl.varpiS k * (ts - T'.pl.manStart (k + 1)) := by
      unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
    rw [hslow_eq]; unfold Tower.TowerData.varpiS
    have h1 := mul_le_mul_of_nonneg_left hσm_le (mul_nonneg hψ0pos.le hdt)
    have hnn : 0 ≤ (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) :=
      mul_nonneg hdt (mul_nonneg hψ0pos.le hσk_pos.le)
    calc T'.pl.psi0 (k + 1) * Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) * (ts -
        T'.pl.manStart (k + 1))
        = T'.pl.psi0 (k + 1) * (ts - T'.pl.manStart (k + 1)) *
          Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := by ring
      _ ≤ T'.pl.psi0 (k + 1) * (ts - T'.pl.manStart (k + 1)) *
          (Real.exp 0.0032 * T'.pl.sigmaFlat k) := h1
      _ = Real.exp 0.0032 * ((ts - T'.pl.manStart (k + 1)) *
          (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)) := by ring
      _ ≤ 1.0033 * 3.8 := mul_le_mul he hel hnn (by norm_num)
      _ ≤ 4 := by norm_num
  have hratioOf : T'.pl.manStart (k + 1) ≤ ts →
      0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2 := by
    intro hms
    have hB := boxAtW ts ⟨hts.1, le_rfl⟩ hcarI hcondI hms
    refine ⟨?_, hB.2.2.2.2.2.2⟩
    have hL := ((winRowsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI) hms).1.1
    have hr := (abs_le.mp hB.2.2.1).1
    have h2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by cega
    have hq : 1.39 ≤ T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
        (T'.pl.manStart (k + 1)) := by linarith
    rw [mul_div_assoc]
    calc (0.63 : ℝ) ≤ 0.95 * 1.39 := by norm_num
      _ ≤ _ := mul_le_mul hL hq (by norm_num) (by linarith [hL])
  have hH1strictT : T.pl.t k < ts → ∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧
      T'.pl.H1m (k + 1) C' ts := fun h0 ↦
    hH1strict_of ts hts h0 hrunS hregS (fun hms ↦ (hexitR.2.2.1 hms).1) hψ0pos hψ800 hslow4 hdmT
      (gposOf ts ⟨hts.1, le_rfl⟩) (winRowsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI) hratioOf hμall
        (hovS ts le_rfl)
      (fun hlt s hs ↦ winPreT s ⟨hs.1.le, hs.2⟩ (fun u hu ↦ hcarI u ⟨hu.1, hu.2.trans hs.2⟩)
        (fun u hu ↦ hcondI u ⟨hu.1, hu.2.trans hs.2⟩) hs.1
        (lt_of_le_of_lt hs.2 hlt))
  have hstrict : (∃ C' : ℝ, 0 < C' ∧ C' < 1000 / T'.pl.psi0 (k + 1) ^ 2 ∧ T'.pl.H1m (k + 1) C' ts) ∧
      ((∀ u ∈ Icc (T'.pl.tIn (k + 1)) ts, ‖T'.pl.Phi (k + 1) u ts‖ < 10 / T'.pl.psi0 (k + 1) ∧
        ‖T'.pl.Phi (k + 1) ts u‖ < 10 / T'.pl.psi0 (k + 1)) ∧
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.pl.N (k + 1) < ‖T'.pl.xi (k + 1) ts‖ ∧ ‖T'.pl.xi (k + 1) ts‖ <
          6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1)) := by
    rcases eq_or_lt_of_le hts.1 with h0 | h0
    · have htIn : T'.pl.tIn (k + 1) = ts := by
        change T'.pl.t (k + 1 - 1) = ts; rw [Nat.add_sub_cancel, htk', h0]
      have hψle : T'.pl.psi0 (k + 1) ≤ 1 / 800 := hexitR.2.1
      have hNpos : 0 < T'.pl.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (k + 1)
      obtain ⟨-, -, hcl⟩ := hprop (k + 1) (by omega) le_rfl
      have htsJ : ts ∈ Icc (T'.pl.tIn (k + 1)) t₁ := ⟨htIn.le, hts.2⟩
      have hΦ1 : T'.pl.Phi (k + 1) ts ts = 1 :=
        (Tower.chain_open_aux_cocycle fun s hs t' ht' ↦
          ⟨(hcl s hs t' ht').1, (hcl s hs t' ht').2.1⟩).1 ts htsJ
      have hR1 : T'.pl.Rhat (k + 1) ts ts = 1 :=
        (Tower.chain_open_aux_cocycle fun s hs t' ht' ↦
          ⟨(hcl s hs t' ht').2.2.1, (hcl s hs t' ht').2.2.2⟩).1 ts htsJ
      have hn1 : ‖(1 : R2 →L[ℝ] R2)‖ = 1 := norm_one
      have h10 : (1 : ℝ) < 10 / T'.pl.psi0 (k + 1) := by
        rw [lt_div_iff₀ hψ0pos]; linarith
      have hW := (winF ts ⟨hts.1, le_rfl⟩ hcarI hcondI) (T.pl.t k) ⟨le_rfl, le_min hts.1 hkms.le⟩
      have hvert : pd 0 (T'.pl.X (k + 1 - 1) (T'.pl.tIn (k + 1))) 0 = 0 ∧
          0 < pd 1 (T'.pl.X (k + 1 - 1) (T'.pl.tIn (k + 1))) 0 := by
        rw [Nat.add_sub_cancel, htIn, ← h0]
        have e0 : T'.pl.xiN k (T.pl.t k) 0 = pd 0 (T'.pl.X k (T.pl.t k)) 0 := by
          simp [Tower.TowerData.xiN, show k ≠ 0 by omega, e]
        have e1 : T'.pl.xiN k (T.pl.t k) 1 = pd 1 (T'.pl.X k (T.pl.t k)) 0 := by
          simp [Tower.TowerData.xiN, show k ≠ 0 by omega, e]
        refine ⟨?_, ?_⟩
        · rw [← e0, hW.2.2.1]; simp [e]
        · rw [← e1]; exact hW.2.2.2.1
      have hxiN : T'.pl.xiN (k + 1) ts = e 0 - e 1 := by
        obtain ⟨R, hR⟩ := hkinT (k + 1) (by omega) le_rfl
        rw [← htIn, xiN_at_insert T' (k + 1) t₁ (htIn.le.trans hts.2) R hR]
        exact seedDir_of_vertical T' (k + 1) (by omega) t₁ hvert
      have hne : ‖(e 0 - e 1 : R2)‖ = Real.sqrt 2 := by
        rw [EuclideanSpace.norm_eq]; simp [e, Fin.sum_univ_two]; norm_num
      have hxi : ‖T'.pl.xi (k + 1) ts‖ = T'.pl.N (k + 1) * Real.sqrt 2 := by
        change ‖T'.pl.N (k + 1) • T'.pl.xiN (k + 1) ts‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos, hxiN, hne]
      have hs2lo : (1 : ℝ) < Real.sqrt 2 := by cega
      have hs2hi : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hrt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have h65 : Real.sqrt 2 < 6.5 / T'.pl.psi0 (k + 1) := by
        rw [lt_div_iff₀ hψ0pos]
        calc Real.sqrt 2 * T'.pl.psi0 (k + 1) ≤
              1.4143 * (1 / 800) := mul_le_mul hs2hi hψle hψ0pos.le (by norm_num)
          _ < 6.5 := by norm_num
      refine ⟨⟨1, one_pos, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [lt_div_iff₀ (pow_pos hψ0pos 2), one_mul]
        calc T'.pl.psi0 (k + 1) ^ 2 ≤ (1 / 800) ^ 2 := pow_le_pow_left₀ hψ0pos.le hψle 2
          _ < 1000 := by norm_num
      · intro s hs u hu
        rw [htIn] at hs
        have hs' : s = ts := le_antisymm hs.2 hs.1
        have hu' : u = ts := le_antisymm hu.2 (hs' ▸ hu.1)
        rw [hs', hu', hR1, hn1]
      · intro u hu
        rw [htIn] at hu
        have hu' : u = ts := le_antisymm hu.2 hu.1
        rw [hu', hΦ1, hn1]; exact ⟨h10, h10⟩
      · rw [hxi, mul_comm (T'.pl.N (k + 1))]
        exact (mul_le_mul_of_nonneg_right hrt hNpos.le).trans_lt
            (mul_lt_mul_of_pos_right hs2lo hNpos)
      · rw [hxi, show 6.5 * T'.pl.N (k + 1) / T'.pl.psi0 (k + 1) =
            T'.pl.N (k + 1) * (6.5 / T'.pl.psi0 (k + 1)) by ring]
        exact mul_lt_mul_of_pos_left h65 hNpos
    · have PRt := preRows ts ⟨hts.1, le_rfl⟩ hcarI
      exact ⟨hH1strictT h0, hH2strict_of ts hts h0 hcarI PRt
          (driveAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI).2
          (fun hms ↦ ⟨boxAtW ts ⟨hts.1, le_rfl⟩ hcarI hcondI hms, helS ts ⟨hts.1, le_rfl⟩ hms⟩)
          (fun u hu hms ↦ (driveAt u ⟨hu.1, hu.2⟩ (fun s hs ↦ hcarI s ⟨hs.1, hs.2.trans hu.2⟩)
            (fun s hs ↦ hcondI s ⟨hs.1, hs.2.trans hu.2⟩)).1.2.2.2.2.1 hms)
          (winF ts ⟨hts.1, le_rfl⟩ hcarI hcondI)
          (fun u hu ↦ residuesM u ⟨hu.1.le, hu.2⟩ hu.1 (fun s hs ↦ hcarI s ⟨hs.1, hs.2.trans hu.2⟩))
          (hΩolder_of ts hts hcarI PRt) (recordsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI)⟩
  have hwinRowsT : StageWindowRing T k T' ts := winRowsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI
  have hκCT : T.pl.t k < ts → ∀ t ∈ Icc (T.pl.t k) ts,
      |(T'.nbg (k + 1) ts).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
          |(T'.nbg (k + 1) ts).kappaC t| ≤ 2 * κc := by
    intro htk t ht
    have PRt := preRows ts ⟨hts.1, le_rfl⟩ hcarI
    have hcl := (kappaC_close_at (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
        (hB' := hB') (hreg := hreg)
      (w := ts) (hw := hts) (hcar := hcarI) (hpre := PRt) (hmuS := hmuS_of ts hts htk hcarI PRt)
        (hthrκ := hthrκ)) t ht
    have hkr := (manR_laws_aux_kread T' (k + 1) ts t ((htin (k + 1) le_rfl).trans ht.1) ht.2).1
    refine ⟨by rw [hkr]; exact hcl.2, ?_⟩
    have hκ0 : 0 < κc := hD.kpos
    have htInle : T'.pl.tIn (k + 1) ≤ T.pl.t k := htin (k + 1) le_rfl
    have htInlt : T'.pl.tIn (k + 1) < ts := htInle.trans_lt htk
    obtain ⟨-, hμ, -, -⟩ := nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext
        aPrevNext ts hrunS hregS (k + 1) (by omega)
      le_rfl htInlt
    have himu : |(T'.nbg (k + 1) ts).imu t| ≤ 1e-7 :=
      pdeR_row4_interval_form_s_asm_2_aux_imu_abs_le_of (T'.nbg (k + 1) ts) hμ
        (hmuS_of ts hts htk hcarI PRt ts ⟨htk, le_rfl⟩) t ⟨htInle.trans ht.1, ht.2⟩
    have hcf := conjFactor_eq_exp_imu K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg
        (k + 1) le_rfl ts ⟨htInlt.le, hts.2⟩ t
      ⟨htInle.trans ht.1, ht.2⟩
    have hcfpos : 0 < T'.conjFactor (k + 1) t := by rw [hcf]; exact Real.exp_pos _
    have hcfle : T'.conjFactor (k + 1) t ≤ 1 + 2 * 1e-7 := by
      rw [hcf]
      have h := Real.abs_exp_sub_one_le (x := (T'.nbg (k + 1) ts).imu t)
          (by linarith [abs_nonneg ((T'.nbg (k + 1) ts).imu t)])
      linarith [(abs_le.mp h).2]
    rw [hkr]
    have hprod : 0 < κc * T'.conjFactor (k + 1) t := mul_pos hκ0 hcfpos
    have hxle : |(T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t)| ≤ 1 + 1e-6 := by
      have h :=
        abs_sub_abs_le_abs_sub ((T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t)) 1
      rw [abs_one] at h; linarith [hcl.2]
    have hκeq : |(T'.nbg (k + 1) t).kappaC t| =
        |(T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t)| *
            (κc * T'.conjFactor (k + 1) t) := by
      rw [abs_div, abs_of_pos hprod, div_mul_cancel₀ _ hprod.ne']
    rw [hκeq]
    have hcf2 : κc * T'.conjFactor (k + 1) t ≤ κc * (1 + 2 * 1e-7) :=
      mul_le_mul_of_nonneg_left hcfle hκ0.le
    nlinarith [hxle, hcf2, abs_nonneg
        ((T'.nbg (k + 1) t).kappaC t / (κc * T'.conjFactor (k + 1) t)), hprod.le, hκ0.le]
  have hGexpT : T'.pl.manStart (k + 1) ≤ ts → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) ts,
      0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
        T'.pl.growth (k + 1) u := fun hms ↦
    hGexp_of ts hts (hkms.trans_le hms) hms hrunS hregS (hexitR.2.2.1 hms).1 hψ0pos hψ800
      (hslow4 hms) (hdmT hms)
      (gposOf ts ⟨hts.1, le_rfl⟩) (winRowsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI) (hratioOf hms) hμall
        (hovS ts le_rfl)
  have hcapT : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u ≤
      Real.exp (1 / 2) * Real.exp Λnext := by
    rcases eq_or_lt_of_le hts.1 with h0 | htk
    · intro u hu
      rw [le_antisymm (hu.2.trans_eq h0.symm) hu.1, hG1]
      have h1 : (1 : ℝ) ≤ Real.exp Λnext := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 hΛ0
      have h2 : (1 : ℝ) ≤ Real.exp (1 / 2) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by norm_num)
      exact one_le_mul_of_one_le_of_one_le h2 h1
    · have PRt := preRows ts ⟨hts.1, le_rfl⟩ hcarI
      exact hcapG_of ts hts htk hrunS hregS (fun hms ↦ (hexitR.2.2.1 hms).1) hψ0pos hψ800
          hslow4 hcarI PRt
        (fun s hs ↦
          (recordsAt s ⟨hs.1, hs.2⟩ (fun u hu ↦ hcarI u ⟨hu.1, hu.2.trans hs.2⟩) (fun u hu ↦
            hcondI u ⟨hu.1, hu.2.trans hs.2⟩)).1)
        (hgrowOf ts hts htk hcarI PRt (gposOf ts ⟨hts.1, le_rfl⟩) (gcapOf ts ⟨hts.1, le_rfl⟩)) hdmT
          (gposOf ts ⟨hts.1, le_rfl⟩)
        (winRowsAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI) hratioOf hμall (hκCT htk) (hovS ts le_rfl)
  have hGw1 : ∀ u ∈ Icc (T.pl.t k) ts, (1 / 2 : ℝ) < T'.pl.growth (k + 1) u := by
    intro u hu
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · exact (hweak u ⟨hu.1, hlt⟩).2.1 u ⟨hu.1, le_rfl⟩
    rw [heq]
    rcases eq_or_lt_of_le hts.1 with h0 | htk
    · rw [← h0, hG1]; norm_num
    rcases lt_or_ge ts (T'.pl.manStart (k + 1)) with hlt' | hms
    · exact lt_of_lt_of_le (by norm_num)
          ((winPreT ts ⟨hts.1, le_rfl⟩ hcarI hcondI htk hlt').2.2.2 ts ⟨hts.1, le_rfl⟩).1
    · have hms1 : 1 ≤ T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) :=
        (winG4At ts ⟨hts.1, le_rfl⟩ hcarI hcondI hms (T'.pl.manStart (k + 1)) ⟨hkms.le, le_rfl⟩).1
      have hfl := (hGexpT hms ts ⟨hms, le_rfl⟩).2
      linarith
  have he920 : Real.exp (1 / 2) < 2 := by cega
  have hGw2 : ∀ u ∈ Icc (T.pl.t k) ts, T'.pl.growth (k + 1) u < 2 * Real.exp Λnext := fun u hu ↦
    (hcapT u hu).trans_lt (mul_lt_mul_of_pos_right he920 (Real.exp_pos Λnext))
  have hGwT : GwClause T T' k Λnext ts := by unfold GwClause; exact ⟨hGw1, hGw2⟩
  refine ⟨hrecT, hcarT, hLgCT, hclassT, ⟨C, εring, H.1, H.2⟩, hexitR, hSzCnT, hdmT, hboxT, hgrowCnT,
      hGexpT, hcapT, hwinRowsT, hκCT, hGwT, ?_⟩
  have hnodesT : StageNodes En T' k ts := by
    rcases eq_or_lt_of_le hts.1 with h0 | h0
    · subst h0
      have hP := pre (T.pl.t k) ⟨le_rfl, le_rfl⟩ hcarI
      have hL0 : T'.Lnode0 (excLetter En) 0 (T.pl.t k) :=
        pdeR_rowBase0 (h := mkCtx (T.pl.t k) ⟨le_rfl, le_rfl⟩ hcarI) (hNR := hNR) (hψ1 := hψ1)
          (hexc := hexcPre)
          (hnode1 := hP.2.2.2.2.1 1 le_rfl hk1 (Or.inr rfl))
          (hts2 := by
            have h := hlife (T.pl.t k) ⟨le_rfl, hts.2⟩ 1 le_rfl hk1
            have h0 : T'.pl.tIn 1 = 0 := by
              change T'.pl.t (1 - 1) = 0
              exact (mkCtx (T.pl.t k) ⟨le_rfl, le_rfl⟩ hcarI).baseRun.t_zero
            rw [h0, sub_zero] at h; exact h)
      exact ⟨fun m h1 hm ↦ hP.2.2.2.2.1 m h1 hm (Or.inr rfl), hpark.2.2.2.1, fun m h1 hm _ ↦
          hP.2.2.2.2.2.1 m h1 hm (Or.inr rfl), hL0, hP.2.2.2.2.2.2.2.1,
        hexcPre (T.pl.t k) ⟨ht0, le_rfl⟩, fun u hu ↦
          hspeed0 u ⟨(ht0.trans (le_of_eq htk'.symm)).trans hu.1, hu.2⟩,
        fun u hu ↦ hphase0 u ⟨(ht0.trans (le_of_eq htk'.symm)).trans hu.1, hu.2⟩⟩
    · exact hrecT.2.2.2.2.2.1 h0
  have hwinS : ts < T'.pl.manStart (k + 1) → ts - T.pl.t k < 1.09 / T.pl.sigmaFlat (k - 1) := by
    intro hms
    have h := hrecT.2.2.2.2.2.2.2.1
    rw [min_eq_left hms.le] at h
    have hσ := hσk1 hk1
    have : 0.96 / T.pl.sigmaFlat (k - 1) < 1.09 / T.pl.sigmaFlat (k - 1) :=
      div_lt_div_of_pos_right (by norm_num) hσ
    linarith
  have hnrsT : ∀ v : R2,
      |inner ℝ (Tower.unitVec (T'.pl.xi k ts))
        ((fderiv ℝ (T'.pl.uL k ts) 0 -
          (T'.conjFactor k ts * T'.pl.Omega k ts) •
            ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi k ts)))
              (perp (Tower.unitVec (T'.pl.xi k ts)))) v)| ≤
      T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k * ‖v‖ := by
    intro v
    have hPs := pre ts ⟨hts.1, le_rfl⟩ hcarI
    have h := (pdeR_leverNormalRow (h := mkCtx ts ⟨hts.1, le_rfl⟩ hcarI) (hk := hk1)
      (hkout := ⟨(hPs.1 k hk1 le_rfl).1, hPs.2.1 k hk1 le_rfl⟩)
      (hthrNnr := hthrNnr) (hthrNnrAbs := ⟨hthrNnrAbs.1, hslackCn⟩)) ts ⟨hts.1, le_rfl⟩ v
    simp only [Tower.unitVec, one_div]
    exact h
  obtain ⟨ε₁, hε₁, hO⟩ := chainR_open (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hB' := hB') (hreg := hreg) (hlam := hlam)
    (ts := ts) (hts := hts) (hhalf := hhalf) (hhalfExc := hhalfExc)
    (C := C) (εring := εring) (H := H.1) (hnodes := hnodesT) (hH1s := hstrict.1) (hH2s := hstrict.2)
    (hnrs := hnrsT) (hslackCε := hslackCε)
    (hcontG := hcontG) (hcontXi := hcontXi) (hdrive := hrecT.2.1) (hwin := hwinS)
    (ρ := ρ) (hf1 := hf1) (hψ1 := hψ1)
    (hψhalf := (driveAt ts ⟨hts.1, le_rfl⟩ hcarI hcondI).1.2.2.2.2.2.2.2.2 ts ⟨hts.1, le_rfl⟩)
      (hL0core := hL0core) (hL0room := hL0room) (hcar := hcarT)
  obtain ⟨ε₂, hε₂, hF⟩ := exists_margin_right hts.1 hts.2 hcontG hGw1
  obtain ⟨ε₃, hε₃, hC⟩ := exists_margin_right (f := fun u ↦ -T'.pl.growth (k + 1) u)
      (c := -(2 * Real.exp Λnext)) hts.1 hts.2
    hcontG.neg (fun u hu ↦ neg_lt_neg (hGw2 u hu))
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun s hs hst ↦
    ⟨hO s ⟨hs.1, hs.2.trans_le (by linarith [min_le_left ε₁ (min ε₂ ε₃)])⟩ hst, ?_⟩⟩
  have hF' :=
    hF s ⟨hs.1, hs.2.trans_le (by linarith [min_le_right ε₁ (min ε₂ ε₃), min_le_left ε₂ ε₃])⟩ hst
  have hC' :=
    hC s ⟨hs.1, hs.2.trans_le (by linarith [min_le_right ε₁ (min ε₂ ε₃), min_le_right ε₂ ε₃])⟩ hst
  unfold GwClause
  exact ⟨hF', fun u hu ↦ by have h := hC' u hu; linarith⟩

end Chain
end Tower
end EulerBlowup.Ring
