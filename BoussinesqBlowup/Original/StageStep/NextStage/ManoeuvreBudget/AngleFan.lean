/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.WellFormed

/-!
# The child's flat value and the angle fan on the manoeuvre

The child's background flat value at `t k` is at least `1` and does not depend on the freezing time
after `t k` (`one_le_aflat_child_tk`), so along a partial run with its records the child's
background is well formed (`wf_of_records`). `angle_fan_of_stage` gives the angle fan of a stage:
nonzero frames, ordered angles, nonnegative older shear rates and steering angles summing to at
most `0.00691` (`psi0Sched_sum_le`). The schedule lemmas `frakA_steerSched_growth`,
`lever_bounds_of_stage` and `psi0_next_small_of_stage` give the growth of the amplitude and
steering scales, the lever bounds at the manoeuvre start and the smallness of the next steering
angle, and `chain_drive_man_budget_aux_windows` collects the windows used by the budget.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The older flat values sum to at most `2e-10 Aflat k'`, and `Aflat k' ≥ 1e10^k' Aflat 0`. -/
private theorem one_le_aflat_child_tk_aux_geom {κ : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k) :
    ∀ k', k' ≤ k → (∑ i ∈ Finset.range k', T.Aflat i) ≤ 2e-10 * T.Aflat k' ∧
    (1e10 : ℝ) ^ k' * T.Aflat 0 ≤ T.Aflat k' := by
  have hR := hS.1
  intro k'
  induction k' with
  | zero =>
    intro _
    have h0 := hR.Aflat_pos 0 (Nat.zero_le _)
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    exact ⟨by positivity, le_rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hρ : (1e10 : ℝ) ≤ T.rho (n + 1) := hR.S7_rho (n + 1) (by omega) hn
    have hAn : 0 < T.Aflat n := hR.Aflat_pos n (by omega)
    have hA0 : 0 < T.Aflat 0 := hR.Aflat_pos 0 (Nat.zero_le _)
    have hstep : 1e10 * T.Aflat n ≤ T.Aflat (n + 1) := by
      have h : T.rho (n + 1) = T.Aflat (n + 1) / T.Aflat n := by rfl
      rw [h, le_div_iff₀ hAn] at hρ
      linarith
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ]
      nlinarith
    · rw [pow_succ]
      nlinarith

/-- The child's background flat value at `t k` is at least `1`. -/
private theorem one_le_aflat_child_tk_aux_core {κ : ℝ} {Pr : Profiles} {Cg Cε : ℝ → ℝ}
    {T : TowerData κ Pr} {k : ℕ}
    (hk : 1 ≤ k) (hS : T.State Cg k) (habs : T.Abs10Sched Cε (k + 1))
    (hJ : ∀ i, i ≤ k → SiteJetBounds T (T.epsJ Cε) i (T.t k)) :
    1 ≤ (T.bg (k + 1) (T.t k)).Aflat := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hR := hS.1
  set tk := T.t k
  have htIn : (T.bg (k + 1) tk).tIn = tk := by rfl
  have hTh : (T.bg (k + 1) tk).Th ((T.bg (k + 1) tk).tIn) = fun x ↦ ∑ i ∈ Finset.range (k + 1),
      T.θL i tk x := by
    rw [htIn]
    funext x
    change T.Thlt (k + 1) (min tk tk) x = _
    rw [min_self]; rfl
  have hdiff : ∀ i ∈ Finset.range (k + 1), DifferentiableAt ℝ (T.θL i tk) 0 := fun i hi ↦
    (hJ i (Nat.lt_succ_iff.mp (Finset.mem_range.1 hi))).diffθ
  have hpd : ∀ j : Fin 2, pd j (fun x ↦ ∑ i ∈ Finset.range (k + 1), T.θL i tk x) 0 =
      ∑ i ∈ Finset.range (k + 1), pd j (T.θL i tk) 0 := by
    intro j
    change fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range (k + 1), T.θL i tk x) 0 (e j) = _
    rw [fderiv_fun_sum hdiff, sum_apply]
    rfl
  have hG : (T.bg (k + 1) tk).G ((T.bg (k + 1) tk).tIn) =
      ∑ i ∈ Finset.range (k + 1), ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1) := by
    unfold Layer.Background.G
    rw [hTh, hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  have hAflat : (T.bg (k + 1) tk).Aflat = ‖∑ i ∈ Finset.range (k + 1),
      ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)‖ := by
    unfold Layer.Background.Aflat; rw [hG]
  rw [hAflat, Finset.sum_range_succ]
  have hA : ∀ i, T.Agrad i tk = ‖T.Theta i tk • T.xi i tk‖ := fun i ↦ by
    unfold TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  have heps : ∀ i, i ≤ k → 0 ≤ T.epsJ Cε i ∧ T.epsJ Cε i ≤ 1e-8 := by
    intro i hi
    refine ⟨(habs.1 i (by omega)).1, (habs.2 i (by omega)).trans ?_⟩
    have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith)
    nlinarith
  have hg : ∀ i, i ≤ k → ‖((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1) -
      T.Theta i tk • T.xi i tk‖ ≤ T.epsJ Cε i * T.Agrad i tk :=
    fun i hi ↦ (hJ i hi).theta
  have hsz := TowerEstimates.TowerData.schedule_sizes T k Cg hS
  have hwin : ∀ i, i ≤ k → T.Agrad i tk ≤ 3 * T.Aflat i := by
    intro i hi
    have hAi : 0 < T.Aflat i := hR.Aflat_pos i hi
    have hti : T.t i ≤ tk := by
      rcases eq_or_lt_of_le hi with h | h
      · rw [h]
      · exact (hR.t_mono (show i ∈ {i | i ≤ k} from hi) (show k ∈
            {i | i ≤ k} by change k ≤ k; exact le_rfl) h).le
    obtain ⟨-, hup⟩ := hR.S4_grad i hi tk ⟨hti, le_rfl⟩
    have hexp : (1 + TowerData.ηrel) * (∑ k' ∈ Finset.Ico i k, T.incrA i k') +
        TowerData.ηabs ≤ 1 := by
      rcases Nat.eq_zero_or_pos i with h0 | hi1
      · subst h0
        have : ∀ k', T.incrA 0 k' = 0 := fun k' ↦ by unfold TowerData.incrA; simp
        simp only [this, Finset.sum_const_zero, mul_zero, zero_add, TowerData.ηabs]; norm_num
      · have h := hsz.2.2.2.2.2.1 i hi1 hi
        rw [Finset.sum_Ico_succ_top (by omega : i ≤ k)] at h
        have hnn : 0 ≤ T.incrA i k := by
          obtain ⟨fA, ρ, hGL, -, -, hθ⟩ :=
            TowerEstimates.TowerData.schedule_prefix T k hS.1.toStateCore
          obtain ⟨hθpos, -⟩ := Schedule.Lm_le_pos_aux fA ρ hGL
          have hsteer : 0 < T.steer i := by
            change 0 < (T.P i).steer
            rw [(hS.1.sched i hi1 hi).1, ← hθ i (by omega)]
            exact hθpos i
          have hς : 0 < T.varsigma k := (hsz.2.2.2.2.2.2.2.2.2.2 k hk le_rfl).1
          have hAf : 0 ≤ T.frakA (i - 1) := (mul_pos hκ (hS.1.Aflat_pos (i - 1) (by omega))).le
          unfold TowerData.incrA
          rw [ite_eq_right (by omega)]
          have := Real.rpow_nonneg hAf (1 / 6 : ℝ)
          positivity
        simp only [TowerData.ηrel, TowerData.ηabs] at h ⊢
        nlinarith
    have h3 :
        Real.exp ((1 + TowerData.ηrel) *
          (∑ k' ∈ Finset.Ico i k, T.incrA i k') + TowerData.ηabs) ≤ 3 :=
      (Real.exp_le_exp.2 hexp).trans (by have := Real.exp_one_lt_d9; linarith)
    rw [div_le_iff₀ hAi] at hup
    nlinarith
  obtain ⟨hsum, hpow⟩ := one_le_aflat_child_tk_aux_geom T k hS k le_rfl
  have hA0 : T.Aflat 0 = T.base.A0 := by
    have hf : ‖frameE2 (T.ψ (T.t 0))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [frameE2, Real.norm_eq_abs, sq_abs]
      simp [e, Real.sin_sq_add_cos_sq]
    have hN0 : 0 < T.base.N0 := T.base.N0_pos
    have hA0p : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
    unfold TowerData.Aflat TowerData.Agrad
    simp only [TowerData.Theta, TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
        Real.norm_eq_abs, hf,
      mul_one, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0, abs_of_pos hA0p]
    field_simp
  have hAk : (1e10 : ℝ) ≤ T.Aflat k := by
    have h1 : (1e10 : ℝ) ^ k ≥ 1e10 := by
      calc (1e10 : ℝ) ^ k ≥ (1e10 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk
        _ = 1e10 := pow_one _
    have h2 : 1 ≤ T.Aflat 0 := by rw [hA0]; exact T.base.A0_ge
    nlinarith
  have hmain : ‖((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1)‖ ≥
      (1 - 1e-8) * T.Aflat k := by
    have h := hg k le_rfl
    have hn := norm_sub_norm_le (T.Theta k tk • T.xi k tk)
        (((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1))
    rw [norm_sub_rev] at hn
    have hAeq : T.Agrad k tk = T.Aflat k := rfl
    rw [← hA k, hAeq] at hn
    rw [hAeq] at h
    have := (heps k le_rfl).2
    nlinarith
  have holder : ‖∑ i ∈ Finset.range k, ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)‖ ≤
      7 * (2e-10 * T.Aflat k) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range k, ‖((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)‖ ≤
          ∑ i ∈ Finset.range k, 7 * T.Aflat i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := (Finset.mem_range.1 hi).le
          have h1 : ‖((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)‖ ≤
              T.epsJ Cε i * T.Agrad i tk + T.Agrad i tk := by
            have h := hg i hik
            have hn := norm_sub_norm_le (((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1))
                (T.Theta i tk • T.xi i tk)
            rw [← hA i] at hn
            linarith
          have hApos : 0 ≤ T.Agrad i tk := by unfold TowerData.Agrad; positivity
          have := hwin i hik
          have := (heps i hik).2
          have := (heps i hik).1
          nlinarith
      _ = 7 * ∑ i ∈ Finset.range k, T.Aflat i := by rw [Finset.mul_sum]
      _ ≤ 7 * (2e-10 * T.Aflat k) := by gcongr
  have hlow : ‖∑ i ∈ Finset.range k, ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1) +
      ((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1)‖ ≥
      ‖((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1)‖ - ‖∑ i ∈ Finset.range k,
        ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)‖ := by
    have h := norm_sub_norm_le ((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1)
        (-(∑ i ∈ Finset.range k, ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1)))
    rw [sub_neg_eq_add, norm_neg] at h
    rw [show ∑ i ∈ Finset.range k, ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1) +
        ((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1) =
        ((pd 0 (T.θL k tk) 0) • e 0 + (pd 1 (T.θL k tk) 0) • e 1) + ∑ i ∈ Finset.range k,
        ((pd 0 (T.θL i tk) 0) • e 0 + (pd 1 (T.θL i tk) 0) • e 1) from add_comm _ _]
    exact h
  nlinarith

/-- In every tower that agrees up to stage `k`, the child's background flat value does not depend on
the freezing time after `t k` and is at least `1`. -/
theorem one_le_aflat_child_tk {κ : ℝ} {Pr : Profiles} {Cg Cε : ℝ → ℝ} {T T' : TowerData κ Pr}
    {k : ℕ} (hk : 1 ≤ k)
    (hS : T.State Cg k)
    (habs : T.Abs10Sched Cε (k + 1)) (hJ : ∀ i, i ≤ k → SiteJetBounds T (T.epsJ Cε) i (T.t k))
    (hag : T.AgreesUpTo T' k) :
    (∀ ts : ℝ, T.t k ≤ ts → (T'.bg (k + 1) ts).Aflat = (T'.bg (k + 1) (T.t k)).Aflat) ∧
    1 ≤ (T'.bg (k + 1) (T.t k)).Aflat := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have htk' : T'.t k = T.t k := (hag.times k le_rfl).1
  have htIn'' : T'.tIn (k + 1) = T.t k := by
    unfold TowerData.tIn; rw [Nat.add_sub_cancel]; exact htk'
  refine ⟨fun ts hts ↦ ?_, ?_⟩
  · have e1 : (T'.bg (k + 1) ts).Th ((T'.bg (k + 1) ts).tIn) =
        (T'.bg (k + 1) (T.t k)).Th ((T'.bg (k + 1) (T.t k)).tIn) := by
      funext x
      change T'.Thlt (k + 1) (min (T'.tIn (k + 1)) ts) x =
          T'.Thlt (k + 1) (min (T'.tIn (k + 1)) (T.t k)) x
      rw [htIn'', min_eq_left hts, min_self]
    unfold Layer.Background.Aflat Layer.Background.G
    rw [e1]
  · have hbg : T'.bg (k + 1) (T.t k) = T.bg (k + 1) (T.t k) :=
      bg_eq_of_agrees T T' k hag (k + 1) le_rfl
        (by unfold TowerData.tIn; rw [Nat.add_sub_cancel]) (T.t k) le_rfl
    rw [hbg]
    exact one_le_aflat_child_tk_aux_core hk hS habs hJ

/-- Along a partial run with its partial differential equation records, the child's background is
well formed with flat value at least `1`. -/
theorem wf_of_records {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Ioc (T.t k) t₁)
    (hpde : ∀ s ∈ Icc (T.t k) ts, StagePDE Cg T' k s) :
    (T'.bg (k + 1) ts).WellFormed ∧ 1 ≤ (T'.bg (k + 1) ts).Aflat := by
  have hk : 1 ≤ k := hD.hk
  have hmonoS := hD.state.1.t_mono
  have hmono' : MonotoneOn T.t {i | i ≤ k} := hmonoS.monotoneOn
  have htk' : T'.t k = T.t k := (hrun.1.times k le_rfl).1
  have htk1' : T'.t (k - 1) = T.t (k - 1) := (hrun.1.times (k - 1) (Nat.sub_le k 1)).1
  have hmono : T.t (k - 1) ≤ T.t k := hmono' (by simp) (by simp) (Nat.sub_le k 1)
  have h0 : 0 ≤ T.t k := by
    have := hmono' (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (Nat.zero_le k)
    rw [hD.state.1.t_zero] at this; exact this
  obtain ⟨hAeq, hA1⟩ := one_le_aflat_child_tk (Cε := Cε) hk hD.state hD.abs10
    (fun i hi ↦ hD.jetsPrefix i hi (T.t k)
      ⟨hmono' (show i ∈ {i | i ≤ k} from hi) (show k ∈ {i | i ≤ k} from le_refl k) hi,
      le_rfl⟩) hrun.1
  refine ⟨?_, by rw [hAeq ts hts.1.le]; exact hA1⟩
  have hdiff : DifferentiableAt ℝ T'.ψ ts := by
    rcases hts.2.eq_or_lt with h | h
    · rw [h]; exact hrun.2.2.2.2.2.2.2.2.2.2.1.2.1
    · exact ((hrun.2.2.2.2.2.2.2.2.2.1).differentiableOn (by simp)).differentiableAt
        (Icc_mem_nhds (h0.trans_lt hts.1) h)
  have hrun' := Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun hmono'
      ⟨hts.1.le, hts.2⟩ hdiff
  obtain ⟨⟨R, hK, hamp, K, hS4, hG, _⟩, -⟩ := hpde ts ⟨hts.1.le, le_rfl⟩ k hk le_rfl
  obtain ⟨R₂, hK₂, hlink₂⟩ := hrun'.2.2.2.2.2.2.2.2.2.2.2.2.2 k hk (Nat.le_succ k)
  have hlink : ∀ t' ∈ Icc (T'.tIn k) ts, ∀ x,
      T'.θL k t' x = Layer.thetaLayer Pr (T'.P k) R (T'.N (k - 1)) t' x ∧
      T'.omL k t' x = Layer.omegaLayer Pr (T'.P k) R (T'.N (k - 1)) t' x ∧
      T'.uL k t' x = Layer.uLayer Pr (T'.P k) R (T'.N (k - 1)) t' x := by
    intro t' ht' x
    obtain ⟨e1, e2, e3, -, -⟩ := layer_congr_of_isKinOn T' k ts (T'.N (k - 1)) R₂ R hK₂ hK t' ht' x
    obtain ⟨l1, l2, l3⟩ := hlink₂ t' ht' x
    exact ⟨l1.trans e1, l2.trans e2, l3.trans e3⟩
  have hPk : T'.P k = T.P k := (hrun.1.params k le_rfl).1
  have hNu : Layer.NthrUniform Pr (T'.P k).β (Cg (T'.P k).β) ≤ (T'.P k).N := by
    have h := hD.thr k hk le_rfl
    unfold TowerData.N at h
    rw [ite_eq_right (by omega)] at h
    rw [hPk]
    exact (hD.nuni _ (T.P k).β_pos).trans h
  have hτ : T'.tIn (k + 1) < ts := by
    change T'.t (k + 1 - 1) < ts; rw [Nat.add_sub_cancel, htk']; exact hts.1
  have hmono'' : T'.tIn k ≤ T'.tIn (k + 1) := by
    change T'.t (k - 1) ≤ T'.t (k + 1 - 1); rw [Nat.add_sub_cancel, htk', htk1']; exact hmono
  exact wf_step Cg T' k ts hτ hmono'' hS4.wf R K hS4 hG hamp hlink hNu

/-- The child's flat value is positive. -/
theorem chain_drive_man_budget_aux_aflat4 {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) :
    0 < T'.Aflat4 (k + 1) := by
  have hk := hD.hk
  have hSR := hD.state.1
  have hag := hrun.1
  have htk : T'.t k = T.t k := (hag.times k le_rfl).1
  have htIn : T'.tIn (k + 1) = T.t k := by unfold TowerData.tIn; rw [Nat.add_sub_cancel]; exact htk
  have hti : ∀ i, i ≤ k → T.t i ≤ T.t k := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} from hi) (show k ∈
          {i | i ≤ k} by change k ≤ k; exact le_rfl) h).le
  have hJ : ∀ i, i ≤ k → SiteJetBounds T (T.epsJ Cε) i (T.t k) := fun i hi ↦
    hD.jetsPrefix i hi (T.t k) ⟨hti i hi, le_rfl⟩
  have h := (one_le_aflat_child_tk hk hD.state hD.abs10 hJ hag).2
  have e : T'.Aflat4 (k + 1) = (T'.bg (k + 1) (T.t k)).Aflat := by
    have h1 : (T'.bg (k + 1) (T.t k)).tIn = T.t k := htIn
    unfold TowerData.Aflat4 TowerData.Glt Layer.Background.Aflat
    rw [h1, htIn]
  rw [e]; linarith

/-- On the manoeuvre the parent's tilt stays below `π / 2` in size. -/
theorem chain_drive_man_budget_aux_tilt {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    ∀ u ∈ Icc (T.t k) ts, |T'.tauTilt k u| < Real.pi / 2 := by
  obtain ⟨hκ, hk, _, ht0D, htks, htst, -, -, -, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨-, -, -, hnew, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hψ0, hψle, -, -⟩ := hnew hms
  have hSR := hD.state.1
  have hπ : (1e-3 : ℝ) < Real.pi / 2 := by have := Real.pi_gt_three; linarith
  have htk0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]
    · exact (hSR.t_mono (show 0 ∈ {i : ℕ | i ≤ k} from show 0 ≤ k from Nat.zero_le _)
        (show k ∈ {i : ℕ | i ≤ k} from show k ≤ k from le_rfl) hpos).le
  have hdiffS : DifferentiableAt ℝ T'.ψ ts := by
    obtain ⟨-, hd1, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
    rcases eq_or_lt_of_le htst with h1 | h1
    · rw [h1]; exact hd1
    · have hc : ContDiffOn ℝ 1 T'.ψ (Icc 0 t₁) := hrun.2.2.2.2.2.2.2.2.2.1.of_le (by norm_cast)
      exact (hc.differentiableOn (by norm_num) ts ⟨htk0.trans htks, h1.le⟩).differentiableAt
        (Icc_mem_nhds (lt_of_le_of_lt htk0 (lt_of_lt_of_le ht0D hms)) h1)
  have hrunS : IsPartialRun T T' k c βnext ts :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun hSR.t_mono.monotoneOn
      ⟨htks, htst⟩ hdiffS
  obtain ⟨-, hPDE, -⟩ := hrec ts ⟨htks, le_rfl⟩
  obtain ⟨⟨Rk, -, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  obtain ⟨-, ψref, pe, C, SD, hinit, hlaw, hexc, hdec⟩ := hrunS.2.2.2.2.2.2.2.2.2.2.2.2.1 hms
  obtain ⟨sv, σv, -, -, -, -, hpe, -⟩ := hexc
  have hϖ : 0 < T'.varpiS k := by
    obtain ⟨hSCm, -, -⟩ := hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩
    obtain ⟨hA1, -⟩ := hSCm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
    have hAf := (hlay k le_rfl).1
    rw [le_div_iff₀ hAf] at hA1
    have hApos : 0 < T'.Agrad k (T'.manStart (k + 1)) := lt_of_lt_of_le (by positivity) hA1
    change 0 < T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
    exact mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ hApos))
  have harc : ∀ x : ℝ, |T'.psi0 (k + 1) * (Real.arctan x / T'.psi0 (k + 1))| < Real.pi / 2 := by
    intro x
    rw [mul_div_cancel₀ _ hψ0.ne', abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hprof : ∀ s, 0 ≤ s → |pe s| < Real.pi / 2 := by
    intro s hs
    rw [hpe s hs]
    unfold ReducedSystem.flatRealizedControl
    split_ifs with h1 h2
    · obtain ⟨hH0, hH1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
      change |T'.psi0 (k + 1) * flatStep s| < Real.pi / 2
      rw [abs_of_nonneg (mul_nonneg hψ0.le hH0)]
      calc T'.psi0 (k + 1) * flatStep s ≤ T'.psi0 (k + 1) * 1 := by gcongr
        _ < Real.pi / 2 := by linarith
    · exact harc _
    · exact harc _
  have hpeπ : ∃ ψr : ℝ → ℝ, ψr (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) ts,
        HasDerivWithinAt ψr (-(T'.Strue k t')) (Icc (T'.manStart (k + 1)) ts) t') ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) ts, |T'.ψ t' - ψr t'| < Real.pi / 2 := by
    refine ⟨ψref, hinit, hlaw, fun t' ht' ↦ ?_⟩
    rw [(hdec t' ht').2, add_sub_cancel_left]
    exact hprof _ (chain_drive_classfacts_aux_slow T' k hϖ t' t' ht'.1 le_rfl).1
  have htilt := lever_tilt_eq_excursion T T' k hk c βnext ts hrunS Cg hD.state hHk.wf hpeπ
  intro u hu
  by_cases hum : u ≤ T'.manStart (k + 1)
  · rw [htilt.1 u ⟨hu.1, le_min hu.2 hum⟩, abs_zero]; positivity
  · push Not at hum
    have hτ := htilt.2.2.2 hms ψref hinit hlaw u ⟨hum.le, hu.2⟩
    have hψu := (hdec u ⟨hum.le, hu.2⟩).2
    have hs0 : 0 ≤ T'.slow k u := (chain_drive_classfacts_aux_slow T' k hϖ u u hum.le le_rfl).1
    rw [hτ, hψu, add_sub_cancel_left]
    exact hprof _ hs0

/-- A complex number with tilt below `π / 2` has argument in `(0, π)`, and its tilt is the argument
less `π / 2`. -/
theorem chain_drive_man_budget_aux_arg_tilt (z : ℂ) (hz : z ≠ 0)
    (h : |Complex.arg (z * (starRingEnd ℂ) Complex.I)| < Real.pi / 2) :
    Complex.arg z ∈ Set.Ioo 0 Real.pi ∧ Complex.arg (z * (starRingEnd ℂ) Complex.I) =
      Complex.arg z - Real.pi / 2 := by
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  rw [hI] at h ⊢
  have hnI : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hcoe : ((Complex.arg (z * -Complex.I) : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) +
      (Complex.arg (-Complex.I) : Real.Angle) :=
    Complex.arg_mul_coe_angle hz hnI
  rw [Complex.arg_neg_I] at hcoe
  have hcoe' : ((Complex.arg (z * -Complex.I) : ℝ) : Real.Angle) =
      ((Complex.arg z - Real.pi / 2 : ℝ) : Real.Angle) := by
    cas
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hcoe'
  have hτ := abs_lt.1 h
  have hφ1 := Complex.neg_pi_lt_arg z
  have hφ2 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn0 : n = 0 := by
    have h1 : 2 * Real.pi * (n : ℝ) < 2 * Real.pi * 1 := by rw [← hn]; linarith [hτ.2, hφ1]
    have h2 : 2 * Real.pi * (-1 : ℝ) < 2 * Real.pi * n := by rw [← hn]; linarith [hτ.1, hφ2]
    have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_left h1 h2π.le
    have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_left h2 h2π.le
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hn
  have heq : Complex.arg (z * -Complex.I) = Complex.arg z - Real.pi / 2 := hn
  refine ⟨⟨by linarith, ?_⟩, heq⟩
  rcases lt_or_eq_of_le hφ2 with hlt | heqπ
  · exact hlt
  · exfalso; rw [heqπ] at heq; linarith

/-- For arguments in `(0, π)`, `arg (z conj w) = arg z - arg w`. -/
private theorem chain_drive_man_budget_aux_arg_rel (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hza : Complex.arg z ∈ Set.Ioo 0 Real.pi)
    (hwa : Complex.arg w ∈ Set.Ioo 0 Real.pi) :
    Complex.arg (z * (starRingEnd ℂ) w) = Complex.arg z - Complex.arg w := by
  have hcw : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
  have hcoe : ((Complex.arg (z * (starRingEnd ℂ) w) : ℝ) : Real.Angle) =
      (Complex.arg z : Real.Angle) + (Complex.arg ((starRingEnd ℂ) w) : Real.Angle) :=
    Complex.arg_mul_coe_angle hz hcw
  have hconj : Complex.arg ((starRingEnd ℂ) w) = -Complex.arg w := by
    rw [Complex.arg_conj, ite_eq_right hwa.2.ne]
  rw [hconj] at hcoe
  have hcoe' : ((Complex.arg (z * (starRingEnd ℂ) w) : ℝ) : Real.Angle) =
      ((Complex.arg z - Complex.arg w : ℝ) : Real.Angle) := by
    cas
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hcoe'
  have h1 := Complex.neg_pi_lt_arg (z * (starRingEnd ℂ) w)
  have h2 := Complex.arg_le_pi (z * (starRingEnd ℂ) w)
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn0 : n = 0 := by
    have h1' : 2 * Real.pi * (n : ℝ) < 2 * Real.pi * 1 := by
      rw [← hn]; linarith [hza.1, hza.2, hwa.1, hwa.2]
    have h2' : 2 * Real.pi * (-1 : ℝ) < 2 * Real.pi * n := by
      rw [← hn]; linarith [hza.1, hza.2, hwa.1, hwa.2]
    have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_left h1' h2π.le
    have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_left h2' h2π.le
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hn
  exact hn

/-- The scheduled steering angles of the first `k + 1` stages sum to at most `0.00691`. -/
private theorem psi0Sched_sum_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (h2 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
    (h3 : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m) :
    ∀ n, n ≤ k + 1 → ∑ j ∈ Finset.Icc 1 n, T.psi0Sched j ≤ 0.00691 := by
  have key : ∀ n, 1 ≤ n → n ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 n, T.psi0Sched j ≤ 0.00691 - 0.0005 * T.psi0Sched n := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        have := (h2 1 le_rfl (by omega)).2
        linarith
      · have ih' := ih hm1 (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hr := h3 m hm1 (by omega)
        have hp := (h2 (m + 1) (by omega) hn).1
        linarith
  intro n hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp; norm_num
  · have := key n hn1 hn
    have := (h2 n hn1 hn).1
    linarith

/-- The scheduled tilts up to `k + 1` sum to at most `0.00691`. -/
theorem chain_drive_man_budget_aux_psi0Sched_sum {κ : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k) :
    ∀ n, n ≤ k + 1 → ∑ j ∈ Finset.Icc 1 n, T.psi0Sched j ≤ 0.00691 := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨-, h2, h3, -⟩ := TowerEstimates.TowerData.schedule_sizes T k Cg hS
  exact psi0Sched_sum_le T k h2 h3

/-- The base gradient size is `A0` at every time. -/
theorem chain_drive_man_budget_aux_Agrad0 {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (t' : ℝ) :
    T.Agrad 0 t' = T.base.A0 := by
  have hf : ‖frameE2 (T.ψ t')‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [frameE2, Real.norm_eq_abs, sq_abs]
    simp [e, Real.sin_sq_add_cos_sq]
  have hN0 : 0 < T.base.N0 := T.base.N0_pos
  have hA0p : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  unfold TowerData.Agrad
  simp only [TowerData.Theta, TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
      Real.norm_eq_abs, hf,
    mul_one, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0, abs_of_pos hA0p]
  field_simp

/-- A vector with `v_1 > 0` has argument in `(0, π)`. -/
private theorem chain_drive_man_budget_aux_arg_up (v : R2) (hv : 0 < v 1) :
    Complex.arg (⟨v 0, v 1⟩ : ℂ) ∈
    Ioo 0 Real.pi := by
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge 0 (Complex.arg (⟨v 0, v 1⟩ : ℂ)) with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le h with hlt | heq
      · have := (Complex.arg_neg_iff.1 hlt); simp at this; linarith
      · have := (Complex.arg_eq_zero_iff.1 heq).2; simp at this; linarith
  · rcases lt_or_eq_of_le (Complex.arg_le_pi (⟨v 0, v 1⟩ : ℂ)) with h | h
    · exact h
    · exfalso; have := (Complex.arg_eq_pi_iff.1 h).2; simp at this; linarith

/-- The angle fan of `T'` at a time `u` of stage `k`: nonzero frames, ordered angles, nonnegative
older shear rates and the sum of the steering angles. -/
theorem angle_fan_of_stage {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (u : ℝ)
    (hSR : T.StateCore k) (hlay : ∀ i ≤ k, 0 < T'.Aflat i ∧ T'.t i = T.t i) (hu : T.t k ≤ u)
    (hSC : StageCond T T' k u) (hxi : ∀ i ≤ k, T'.xi i u ≠ 0) (hxiN : ∀ i ≤ k, T'.xiN i u ≠ 0)
    (hψold : ∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069 ∧
      T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.frakA i ^ (-(1 / 6 : ℝ)))
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hsz2 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
    (hsz3 : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m)
    (hψeq : ∀ m ≤ k, T'.psi0 m = T.psi0 m) (hSeq : ∀ m ≤ k + 1, T'.psi0Sched m = T.psi0Sched m)
    (hτk : |T'.tauTilt k u| < Real.pi / 2) :
    (∀ i, i ≤ k → T'.xiN i u ≠ 0 ∧ T'.xi i u ≠ 0 ∧ T'.phiAng i u ∈ Ioo 0 Real.pi) ∧
    (∀ j, j < k → T'.delta j u = T'.phiAng j u - T'.phiAng (j + 1) u ∧
      T'.delta j u ∈ Icc (0.1538 * T'.psi0 (j + 1)) (0.312 * T'.psi0 (j + 1))) ∧
    (∀ i, i < k → T'.phiAng k u ≤ T'.phiAng i u ∧ T'.phiAng i u - T'.phiAng k u ≤
      Real.pi / 2 ∧ 0 ≤ T'.Omega i u) ∧
    (∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069) ∧
    (∑ j ∈ Finset.range k, T'.psi0 (j + 1)) ≤ 0.007 := by
  have hκ : 0 < κ := hSR.kappa_pos
  have hti : ∀ i, i ≤ k → T.t i ≤ T.t k := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} from hi) (show k ∈
          {i | i ≤ k} by change k ≤ k; exact le_rfl) h).le
  have ht'le : ∀ i, i ≤ k → T'.t i ≤ u := fun i hi ↦ by
    rw [(hlay i hi).2]; exact (hti i hi).trans hu
  have htIn'le : ∀ i, i ≤ k + 1 → T'.tIn i ≤ u := fun i hi ↦ by
    change T'.t (i - 1) ≤ u; exact ht'le (i - 1) (by omega)
  have hz : ∀ i, i ≤ k → T'.zc i u ≠ 0 :=
    fun i hi ↦ TowerEstimates.lab_angle_of_tilt_aux_ne (T'.xiN i u) (hxiN i hi)
  have hψsum : ∑ j ∈ Finset.range k, T'.psi0 (j + 1) ≤ 0.007 := by
    have h1 : ∑ j ∈ Finset.range k, T'.psi0 (j + 1) ≤ ∑ j ∈ Finset.range k,
        Real.exp 4e-7 * T.psi0Sched (j + 1) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [hψeq (j + 1) (by omega)]
      exact (hsz1 (j + 1) (by omega) (by omega)).2.2.2
    have h2 : ∑ j ∈ Finset.range k, Real.exp 4e-7 * T.psi0Sched (j + 1) =
        Real.exp 4e-7 * ∑ j ∈ Finset.Icc 1 k, T.psi0Sched j := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j ↦ T.psi0Sched j) 0 k 1, zero_add,
        show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from Finset.Ico_succ_right_eq_Icc 1 k]
    have h3 := psi0Sched_sum_le T k hsz2 hsz3 k (by omega)
    have he : Real.exp 4e-7 ≤ 1.000001 := by cega
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, T.psi0Sched j := by
      exact Finset.sum_nonneg fun j hj ↦
          (hsz2 j (Finset.mem_Icc.1 hj).1 (by have := (Finset.mem_Icc.1 hj).2; omega)).1.le
    rw [h2] at h1
    nlinarith
  have hψabs : |T'.ψ u| ≤ 0.264 := by
    have h := hSC.2.2.2.2.2 u ⟨hu, le_rfl⟩
    have hs : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j = 2 * ∑ j ∈ Finset.Icc 1 (k + 1),
        T.psi0Sched j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hSeq j (Finset.mem_Icc.1 hj).2]
    have h3 := psi0Sched_sum_le T k hsz2 hsz3 (k + 1) le_rfl
    rw [hs] at h
    linarith
  have hφ : ∀ i, i ≤ k → T'.phiAng i u ∈ Ioo 0 Real.pi := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hi1
    · subst h0
      have hcos : 0 < Real.cos (T'.ψ u) := by cas
      have h1 : 0 < T'.xiN 0 u 1 := by
        simp only [TowerData.xiN, ite_true, frameE2]
        simp only [e, Fin.isValue, neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, ne_eq,
            one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero,
            PiLp.single_eq_same, mul_one, zero_add]
        exact hcos
      exact chain_drive_man_budget_aux_arg_up _ h1
    · rcases lt_or_eq_of_le hi with hlt | heq
      · have hab := ((hSC.2.2.1 i hi1 hi).2 (by omega)).tilt u
            ⟨by rw [← (hlay (i + 1) (by omega)).2]; exact ht'le (i + 1) (by omega), le_rfl⟩
        have hψi := hψold i hlt
        have hτ : |T'.tauTilt i u| < Real.pi / 2 := by
          rw [abs_of_nonneg hab.1]; have := Real.pi_gt_three; nlinarith [hab.2, hψi.2.1, hψi.1]
        exact (chain_drive_man_budget_aux_arg_tilt (T'.zc i u) (hz i hi) hτ).1
      · rw [heq]
        exact (chain_drive_man_budget_aux_arg_tilt (T'.zc k u) (hz k le_rfl) hτk).1
  have hδ : ∀ j, j < k → T'.delta j u = T'.phiAng j u - T'.phiAng (j + 1) u ∧
      T'.delta j u ∈ Icc (0.1538 * T'.psi0 (j + 1)) (0.312 * T'.psi0 (j + 1)) := by
    intro j hj
    refine ⟨chain_drive_man_budget_aux_arg_rel _ _ (hz j hj.le) (hz (j + 1) hj)
        (hφ j hj.le) (hφ (j + 1) hj), ?_⟩
    rcases Nat.lt_or_ge (j + 1) k with hj2 | hj1
    · exact (hSC.1 j hj2).angle u ⟨htIn'le j (by omega), le_rfl⟩ (ht'le (j + 1) hj2.le)
    · have hjk : j + 1 = k := by omega
      exact (hSC.2.1 j hjk).angle u ⟨htIn'le j (by omega), le_rfl⟩ (ht'le (j + 1) (by omega))
  have htel : ∀ i, i ≤ k → T'.phiAng i u - T'.phiAng k u = ∑ j ∈ Finset.Ico i k, T'.delta j u := by
    intro i hi
    have key : ∀ n, i ≤ n → n ≤ k → T'.phiAng i u - T'.phiAng n u = ∑ j ∈ Finset.Ico i n,
        T'.delta j u := by
      intro n hin hnk
      induction n, hin using Nat.le_induction with
      | base => simp
      | succ m him ih =>
        rw [Finset.sum_Ico_succ_top him, ← ih (by omega), (hδ m (by omega)).1]; ring
    exact key k hi le_rfl
  have hshear : ∀ i, i < k → 0 ≤ T'.Omega i u := by
    intro i hi
    have hAg : 0 < T'.Agrad i (T'.t (i + 1)) := by
      rcases Nat.eq_zero_or_pos i with h0 | hi1
      · subst h0; rw [chain_drive_man_budget_aux_Agrad0]; exact lt_of_lt_of_le one_pos T'.base.A0_ge
      · have hIL := (hSC.2.2.1 i hi1 hi.le).1
        have ht1 : T'.tIn i ≤ T'.t (i + 1) := by
          change T'.t (i - 1) ≤ T'.t (i + 1)
          rw [(hlay (i - 1) (by omega)).2, (hlay (i + 1) (by omega)).2]
          have := hSR.t_mono (show i - 1 ∈ {i | i ≤ k} by change i - 1 ≤ k; omega)
            (show i + 1 ∈ {i | i ≤ k} by change i + 1 ≤ k; omega) (by omega)
          exact this.le
        have hti1 : T'.t i ≤ T'.t (i + 1) := by
          rw [(hlay i (by omega)).2, (hlay (i + 1) (by omega)).2]
          exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
            (show i + 1 ∈ {i | i ≤ k} by change i + 1 ≤ k; omega) (by omega)).le
        have hw := hIL.A_window (T'.t (i + 1)) ⟨ht1, ht'le (i + 1) (by omega)⟩ hti1
        have := (hlay i hi.le).1
        linarith [hw.1]
    have hσ : 0 < T'.sigmaS2 i := Real.sqrt_pos.2 (mul_pos hκ hAg)
    have hcl : T'.clock i u ∈ Icc (2.12 : ℝ) 2.467 := by
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).clock u ⟨htIn'le i (by omega), le_rfl⟩ (ht'le (i + 1) hi2.le)
      · exact (hSC.2.1 i (by omega)).clock u ⟨htIn'le i (by omega), le_rfl⟩
            (ht'le (i + 1) (by omega))
    have heq : T'.Omega i u = T'.clock i u * T'.sigmaS2 i := by
      unfold TowerData.clock; rw [div_mul_cancel₀ _ hσ.ne']
    rw [heq]; exact mul_nonneg (by linarith [hcl.1]) hσ.le
  refine ⟨fun i hi ↦ ⟨hxiN i hi, hxi i hi, hφ i hi⟩, hδ, fun i hi ↦ ⟨?_, ?_, hshear i hi⟩,
    fun i hi ↦ ⟨(hψold i hi).1, (hψold i hi).2.1⟩, hψsum⟩
  · have h := htel i hi.le
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico i k, T'.delta j u :=
      Finset.sum_nonneg fun j hj ↦ by
        have hjk : j < k := (Finset.mem_Ico.1 hj).2
        have hψ : 0 ≤ T'.psi0 (j + 1) := (hψold j hjk).1.le
        exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.1538) hψ).trans (hδ j hjk).2.1
    linarith
  · have h := htel i hi.le
    have hle : ∑ j ∈ Finset.Ico i k, T'.delta j u ≤ ∑ j ∈ Finset.range k,
        0.312 * T'.psi0 (j + 1) := by
      calc ∑ j ∈ Finset.Ico i k, T'.delta j u ≤ ∑ j ∈ Finset.Ico i k, 0.312 * T'.psi0 (j + 1) :=
            Finset.sum_le_sum fun j hj ↦ (hδ j (Finset.mem_Ico.1 hj).2).2.2
        _ ≤ ∑ j ∈ Finset.range k, 0.312 * T'.psi0 (j + 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ ↦ ?_
            · intro j hj; exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
            · have := (hψold j (Finset.mem_range.1 hj)).1; positivity
    rw [← Finset.mul_sum] at hle
    have := Real.pi_gt_three
    linarith

/-- The angle fan on the manoeuvre: the older wave vectors are ordered within `π / 2` of the parent
with nonnegative vorticity, and their tilts sum to at most `0.007`. -/
theorem chain_drive_man_budget_aux_fan {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (u : ℝ) (hu : u ∈ Icc (T.t k) ts) :
    (∀ i, i ≤ k → T'.xiN i u ≠ 0 ∧ T'.xi i u ≠ 0 ∧ T'.phiAng i u ∈ Ioo 0 Real.pi) ∧
    (∀ j, j < k → T'.delta j u = T'.phiAng j u - T'.phiAng (j + 1) u ∧
      T'.delta j u ∈ Icc (0.1538 * T'.psi0 (j + 1)) (0.312 * T'.psi0 (j + 1))) ∧
    (∀ i, i < k → T'.phiAng k u ≤ T'.phiAng i u ∧ T'.phiAng i u - T'.phiAng k u ≤
      Real.pi / 2 ∧ 0 ≤ T'.Omega i u) ∧
    (∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069) ∧
    (∑ j ∈ Finset.range k, T'.psi0 (j + 1)) ≤ 0.007 := by
  obtain ⟨hκ, _, _, _, _, _, _, _, _, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨-, -, hψold, -, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨_, hxi, hxiN, -, -, -⟩ :=
    chain_drive_classfacts_aux_units NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec u hu
  obtain ⟨hscal1, hscal2, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hD.state.1.t_mono
  obtain ⟨hsz1, hsz2, hsz3, -⟩ := TowerEstimates.TowerData.schedule_sizes T k Cg hD.state
  exact angle_fan_of_stage T T' k u hD.state.1.toStateCore (fun i hi ↦
      ⟨(hlay i hi).1, (hlay i hi).2.2.1⟩) hu.1
    (hrec u hu).1 hxi hxiN hψold hsz1 hsz2 hsz3 (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2)
    (fun m hm ↦ (hscal2 m hm).2)
    (chain_drive_man_budget_aux_tilt NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec hms u hu)

/-- `3.036e9 ≤ 2.8e28^(1/3)`. -/
private theorem chain_drive_man_budget_aux_num3 :
    (3.036e9 : ℝ) ≤ (2.8e28 : ℝ) ^ (1 / 3 : ℝ) := by cega

/-- `2.8e23^(-1/2) ≤ 1.8904e-12`. -/
private theorem chain_drive_man_budget_aux_num2 : (2.8e23 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
    1.8904e-12 := by cega

/-- `0.45 / sqrt 2 ∈ [0.3181, 0.3183]`. -/
theorem chain_drive_man_budget_aux_sqrt2 : (0.3181 : ℝ) ≤ 0.45 / Real.sqrt 2 ∧
    0.45 / Real.sqrt 2 ≤ 0.3183 := by
  cega

/-- The amplitude and steering scales grow geometrically when every stage ratio is large. -/
theorem frakA_steerSched_growth {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5) (hk : 1 ≤ k) :
    T.frakA 0 = 1e5 ∧
    (∀ n, n ≤ k → (1e5 : ℝ) ≤ T.frakA n) ∧
    (∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n ∧ T.frakA n = T.frakA (n - 1) * T.rho n) ∧
    (2.8e28 : ℝ) ≤ T.frakA 1 ∧
    T.steerSched 1 * T.frakA 0 ^ (1 / 6 : ℝ) ≤
      1.2365e-4 * (T.steerSched 2 * T.frakA 1 ^ (1 / 6 : ℝ)) ∧
    (∀ m, 2 ≤ m → m ≤ k →
      T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) ≤
        1.9e-12 * (T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) := by
  have hA0 : T.frakA 0 = 1e5 := by
    unfold TowerData.frakA TowerData.Aflat; rw [chain_drive_man_budget_aux_Agrad0]; exact hnorm
  have hmult : ∀ n, 1 ≤ n → n ≤ k → T.frakA n = T.frakA (n - 1) * T.rho n := by
    intro n hn1 hn
    unfold TowerData.frakA TowerData.rho
    have := hApos (n - 1) (by omega)
    field_simp
  have hρ : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n := hρ28
  have hfloor : ∀ n, n ≤ k → (1e5 : ℝ) ≤ T.frakA n := by
    intro n
    induction n with
    | zero => intro _; rw [hA0]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [hmult (m + 1) (by omega) hm, Nat.add_sub_cancel]
      have := hρ (m + 1) (by omega) hm
      nlinarith
  have hA1 : (2.8e28 : ℝ) ≤ T.frakA 1 := by
    rw [hmult 1 le_rfl hk, Nat.sub_self, hA0]
    have := hρ 1 le_rfl hk
    nlinarith
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have hθ1 : T.steerSched 1 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left (by norm_num)]
  have hθ2 : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
  have hθge3 : ∀ m, 3 ≤ m → T.steerSched m = 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho (m - 1) ^
      (-(1 / 2 : ℝ)) := by
    intro m hm; unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]
  obtain ⟨hθlo, hθhi⟩ := chain_drive_man_budget_aux_sqrt2
  refine ⟨hA0, hfloor, fun n hn1 hn ↦ ⟨hρ n hn1 hn, hmult n hn1 hn⟩, hA1, ?_, ?_⟩
  · rw [hθ1, hθ2]
    have h16 : T.frakA 1 ^ (1 / 6 : ℝ) = T.frakA 0 ^ (1 / 6 : ℝ) * T.rho 1 ^ (1 / 6 : ℝ) := by
      rw [hmult 1 le_rfl hk, Nat.sub_self]
      exact Real.mul_rpow (by rw [hA0]; norm_num) (by linarith [hρ 1 le_rfl hk])
    have hρ6 : (8088 : ℝ) ≤ T.rho 1 ^ (1 / 6 : ℝ) := by
      have h2 : (8088 : ℝ) ≤ (2.8e23 : ℝ) ^ (1 / 6 : ℝ) := by cega
      exact h2.trans (Real.rpow_le_rpow (by norm_num) (hρ 1 le_rfl hk) (by norm_num))
    rw [h16]
    have ha0 : 0 < T.frakA 0 ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (hfpos 0 (by omega)) _
    have : T.frakA 0 ^ (1 / 6 : ℝ) * 1 ≤
        T.frakA 0 ^ (1 / 6 : ℝ) * (1.2365e-4 * T.rho 1 ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha0.le
    nlinarith
  · intro m hm2 hmk
    have hamm : 0 < T.frakA (m - 1) := hfpos (m - 1) (by omega)
    have ham : 0 < T.frakA m := hfpos m (by omega)
    have hρm : 0 < T.rho m := lt_of_lt_of_le (by norm_num) (hρ m (by omega) hmk)
    have hVm : T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ) =
        55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
      rw [hθge3 (m + 1) (by omega), Nat.add_sub_cancel]
      have h1 : T.frakA m ^ (1 / 3 : ℝ) * T.frakA m ^ (1 / 6 : ℝ) = T.frakA m ^ (1 / 2 : ℝ) := by
        cas
      have h2 : T.frakA m ^ (1 / 2 : ℝ) = T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho m ^
          (1 / 2 : ℝ) := by
        rw [hmult m (by omega) hmk]; exact Real.mul_rpow hamm.le hρm.le
      have h3 : T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ)) = 1 := by cas
      calc 55.2 * T.frakA m ^ (1 / 3 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ)) * T.frakA m ^ (1 / 6 : ℝ)
          = 55.2 * (T.frakA m ^ (1 / 3 : ℝ) * T.frakA m ^ (1 / 6 : ℝ)) * T.rho m ^
            (-(1 / 2 : ℝ)) := by ring
        _ = 55.2 * (T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho m ^ (1 / 2 : ℝ)) * T.rho m ^
            (-(1 / 2 : ℝ)) := by rw [h1, h2]
        _ = 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) *
            (T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ))) := by ring
        _ = 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by rw [h3, mul_one]
    rw [hVm]
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · have hm : m = 2 := by omega
      subst hm
      rw [hθ2]
      change 0.45 / Real.sqrt 2 * T.frakA 1 ^ (1 / 6 : ℝ) ≤
          1.9e-12 * (55.2 * T.frakA 1 ^ (1 / 2 : ℝ))
      have ha16 : 0 < T.frakA 1 ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (hfpos 1 hk) _
      have h12 : T.frakA 1 ^ (1 / 2 : ℝ) = T.frakA 1 ^ (1 / 6 : ℝ) * T.frakA 1 ^ (1 / 3 : ℝ) := by
        cas
      have h13 : (3.036e9 : ℝ) ≤ T.frakA 1 ^ (1 / 3 : ℝ) :=
        chain_drive_man_budget_aux_num3.trans (Real.rpow_le_rpow (by norm_num) hA1 (by norm_num))
      rw [h12]
      have : T.frakA 1 ^ (1 / 6 : ℝ) * 0.3183 ≤
          T.frakA 1 ^ (1 / 6 : ℝ) * (1.9e-12 * 55.2 * T.frakA 1 ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) ha16.le
      nlinarith
    · have hρm1 : (2.8e23 : ℝ) ≤ T.rho (m - 1) := hρ (m - 1) (by omega) (by omega)
      have hVm1 : T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) =
          55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
        rw [hθge3 m hm3]
        have h1 : T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (1 / 6 : ℝ) =
            T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hamm]; norm_num
        calc 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho (m - 1) ^ (-(1 / 2 : ℝ)) *
              T.frakA (m - 1) ^ (1 / 6 : ℝ)
            = 55.2 * (T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (1 / 6 : ℝ)) *
              T.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
              linarith
          _ = _ := by rw [h1]
      rw [hVm1]
      have hr : T.rho (m - 1) ^ (-(1 / 2 : ℝ)) ≤ 1.8904e-12 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hρm1 (by norm_num)).trans
          chain_drive_man_budget_aux_num2
      have ha12 : 0 < 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by positivity
      nlinarith

/-- The scheduled slow rates separate: by `1.2365e-4` from stage `0` to `1` and by `1.9e-12` after.
-/
theorem chain_drive_man_budget_aux_sched {κ : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k) (hB : T.BaseOK) (hk : 1 ≤ k) :
    T.frakA 0 = 1e5 ∧
    (∀ n, n ≤ k → (1e5 : ℝ) ≤ T.frakA n) ∧
    (∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n ∧ T.frakA n = T.frakA (n - 1) * T.rho n) ∧
    (2.8e28 : ℝ) ≤ T.frakA 1 ∧
    T.steerSched 1 * T.frakA 0 ^ (1 / 6 : ℝ) ≤
      1.2365e-4 * (T.steerSched 2 * T.frakA 1 ^ (1 / 6 : ℝ)) ∧
    (∀ m, 2 ≤ m → m ≤ k →
      T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) ≤
        1.9e-12 * (T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  exact frakA_steerSched_growth T k hS.1.Aflat_pos
      (TowerEstimates.TowerData.schedule_sizes T k Cg hS).2.2.2.2.2.2.2.2.2.1
      hB.normalisation hk

/-- Numerical bounds on the exponentials used in the budget. -/
theorem chain_drive_man_budget_aux_expnum :
    Real.exp 4e-7 ≤ 1.000001 ∧ Real.exp 0.042 ≤ 1.0439 ∧ Real.exp 0.041 ≤ 1.0428 ∧
    Real.exp 0.0615 ≤ 1.0656 ∧
    Real.exp 5e-7 ≤ 1.000001 ∧ (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) ∧ Real.exp 0.123 ≤ 1.1403 := by
  have key : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.exp x ≤ 1 / (1 - x) := by
    intro x hx hx1
    have h := Real.add_one_le_exp (-x)
    have hpos : 0 < 1 - x := by linarith
    rw [le_div_iff₀ hpos]
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  refine ⟨(key _ (by norm_num) (by norm_num)).trans (by norm_num),
      (key _ (by norm_num) (by norm_num)).trans (by norm_num),
    (key _ (by norm_num) (by norm_num)).trans (by norm_num),
      (key _ (by norm_num) (by norm_num)).trans (by norm_num),
    (key _ (by norm_num) (by norm_num)).trans (by norm_num), ?_, ?_⟩
  · have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  · have h := (key 0.0615 (by norm_num) (by norm_num)).trans
        (by norm_num : (1 : ℝ) / (1 - 0.0615) ≤ 1.0656)
    have h2 : Real.exp 0.123 = Real.exp 0.0615 * Real.exp 0.0615 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos (0.0615 : ℝ)]

/-- The lever bounds of the built layers and of stage `k + 1` at its manoeuvre start. -/
theorem lever_bounds_of_stage {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hκ : 0 < κ)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5)
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hθk : 0 ≤ T.steerSched (k + 1)) (hσ' : ∀ i ≤ k, T'.sigmaFlat i = Real.sqrt (T.frakA i))
    (hAk : 0 < T'.Aflat k ∧ T'.Aflat k = T.Aflat k) (hψeq' : ∀ m ≤ k, T'.psi0 m = T.psi0 m)
    (hψ0' : 0 < T'.psi0 (k + 1))
    (hman : (Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
        T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) ∧
      T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ))) :
    (∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m) ∧
    Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1) ∧
    T'.sigmaFlat k * T'.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.exp (-(5e-7 : ℝ)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ T'.varpiS k ∧
    Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ Real.exp 0.0615 * T'.sigmaFlat k ∧
    (0 < T'.sigmaFlat k ∧ ∀ i, i ≤ k →
      T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧ 0 < T'.sigmaFlat i) := by
  obtain ⟨_, hfloor, _, _, -, -⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have hσ : ∀ i, i ≤ k → T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧ 0 < T'.sigmaFlat i := fun i hi ↦
    ⟨hσ' i hi, by rw [hσ' i hi]; exact Real.sqrt_pos.2 (hfpos i hi)⟩
  have halg : ∀ n, n ≤ k → Real.sqrt (T.frakA n) * T.frakA n ^ (-(1 / 3 : ℝ)) =
      T.frakA n ^ (1 / 6 : ℝ) := by
    intro n hn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hfpos n hn)]; norm_num
  have hbuilt : ∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m := by
    intro m hm1 hmk
    have hψ : T'.psi0 m = T.psi0 m := hψeq' m hmk
    obtain ⟨-, -, hlo, hhi⟩ := hsz1 m hm1 hmk
    have hS : T.psi0Sched m = T.steerSched m * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) := rfl
    rw [(hσ (m - 1) (by omega)).1, hψ]
    have hsq : 0 ≤ Real.sqrt (T.frakA (m - 1)) := Real.sqrt_nonneg _
    have e1 : Real.sqrt (T.frakA (m - 1)) * T.psi0Sched m =
        T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) := by
      grind
    constructor
    · calc Real.sqrt (T.frakA (m - 1)) * T.psi0 m ≤
            Real.sqrt (T.frakA (m - 1)) * (Real.exp 4e-7 * T.psi0Sched m) :=
            mul_le_mul_of_nonneg_left hhi hsq
        _ = _ := by rw [← e1]; ring
    · calc Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ))
          = Real.sqrt (T.frakA (m - 1)) * (Real.exp (-0.042) * T.psi0Sched m) := by rw [← e1]; ring
        _ ≤ Real.sqrt (T.frakA (m - 1)) * T.psi0 m := mul_le_mul_of_nonneg_left hlo hsq
  obtain ⟨⟨hA1w, hA2w⟩, hψeq⟩ := hman
  rw [le_div_iff₀ hAk.1] at hA1w
  rw [div_le_iff₀ hAk.1] at hA2w
  have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAk.2]; rfl
  have ham_lo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA1w hκ.le; linarith
  have ham_hi : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.123 * T.frakA k := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA2w hκ.le; linarith
  have hfk : 0 < T.frakA k := hfpos k le_rfl
  have hampos : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := lt_of_lt_of_le (by positivity) ham_lo
  have hσk := hσ k le_rfl
  have hlo3 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hampos ham_hi (by norm_num)
  have hhi3 : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
      (Real.exp (-(1e-6 : ℝ)) * T.frakA k) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ham_lo (by norm_num)
  have hsplit1 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
      Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]; norm_num
  have hsplit2 : (Real.exp (-(1e-6 : ℝ)) * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      Real.exp 4e-7 * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (Real.rpow_nonneg hfk.le _)
  have hV : T'.sigmaFlat k * (T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ))) =
      T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := by grind
  have hlev_lo : Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1) := by
    rw [hψeq, ← hV]
    have h := mul_le_mul_of_nonneg_left (hlo3.trans' le_rfl) hθk
    rw [hsplit1] at h
    have h2 := mul_le_mul_of_nonneg_left h hσk.2.le
    linarith [h2]
  have hlev_hi : T'.sigmaFlat k * T'.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) := by
    rw [hψeq, ← hV]
    have h := mul_le_mul_of_nonneg_left (hhi3.trans hsplit2) hθk
    have h2 := mul_le_mul_of_nonneg_left h hσk.2.le
    linarith [h2]
  have hsq_lo : Real.exp (-(5e-7 : ℝ)) * T'.sigmaFlat k ≤
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := by
    have h := Real.sqrt_le_sqrt ham_lo
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← hσk.1,
      show (-(1e-6 : ℝ)) * (1 / 2) = -(5e-7 : ℝ) by norm_num] at h
    exact h
  have hsq_hi : Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤
      Real.exp 0.0615 * T'.sigmaFlat k := by
    have h := Real.sqrt_le_sqrt ham_hi
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← hσk.1,
      show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
    exact h
  have hϖ : Real.exp (-(5e-7 : ℝ)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ T'.varpiS k := by
    change _ ≤ T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
    have := mul_le_mul_of_nonneg_left hsq_lo hψ0'.le
    linarith
  refine ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσk.2, hσ⟩

/-- The slow rate is within `e^(±5e-7)` of `psi0 sigmaFlat`, and the rate at the manoeuvre start is
at most `e^0.0615 sigmaFlat k`. -/
theorem chain_drive_man_budget_aux_link {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    (∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m) ∧
    Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1) ∧
    T'.sigmaFlat k * T'.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.exp (-(5e-7 : ℝ)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ T'.varpiS k ∧
    Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ Real.exp 0.0615 * T'.sigmaFlat k ∧
    (0 < T'.sigmaFlat k ∧ ∀ i, i ≤ k →
      T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧ 0 < T'.sigmaFlat i) := by
  obtain ⟨hκ, hk, _, ht0D, _, htst, _, _, _, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hθb, hfrak, _, hnew, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hsz1, -, -, -, -, -, -, -, -, hρ, -⟩ :=
    TowerEstimates.TowerData.schedule_sizes T k Cg hD.state
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hD.state.1.t_mono
  refine lever_bounds_of_stage T T' k hk hκ hD.state.1.Aflat_pos hρ hD.base.normalisation hsz1
      (hθb (k + 1) le_rfl).1
    (fun i hi ↦ (hfrak i hi).2.1) ⟨(hlay k le_rfl).1, (hlay k le_rfl).2.1⟩
    (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2) (hnew hms).1
    ⟨((hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.manStart (k + 1))
      ⟨ht0D.le, le_rfl⟩, ?_⟩
  change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
  rw [hrun.2.2.1, (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 (hms.trans htst)).1]; rfl

/-- The steering angle of stage `k + 1` is tiny and its jet error `e` fits under it. -/
theorem psi0_next_small_of_stage {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T T' : TowerData κ Pr)
    (k : ℕ) (e : ℝ)
    (hk : 1 ≤ k) (hSR : T.StateCore k) (hApos : ∀ n, n ≤ k → 0 < T.Aflat n)
    (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n) (hnorm : κ * T.base.A0 = 1e5)
    (hgrow : ∀ i ≤ k, 1 ≤ i → (1e10 : ℝ) * T.frakA (i - 1) ≤ T.frakA i)
    (hθk : 0 ≤ T.steerSched (k + 1))
    (hAk : 0 < T'.Aflat k ∧ T'.Aflat k = T.Aflat k) (hψ0' : 0 < T'.psi0 (k + 1))
    (hman : (Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
        T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) ∧
      T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ)))
    (habs : T.Abs10Sched Cε (k + 1)) (he : e = T.epsJ Cε k) :
    (0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1.1e-10) ∧ (0 ≤ e ∧ e ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2) ∧
    T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
      (-(1 / 3 : ℝ)) := by
  have hκ : 0 < κ := hSR.kappa_pos
  obtain ⟨_, hfloor, -, hA1, -, -⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  obtain ⟨_, _, _, _, _, he999, _⟩ := chain_drive_man_budget_aux_expnum
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  obtain ⟨⟨hA1w, hA2w⟩, hψeq⟩ := hman
  rw [le_div_iff₀ hAk.1] at hA1w
  rw [div_le_iff₀ hAk.1] at hA2w
  have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAk.2]; rfl
  have ham_lo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA1w hκ.le; linarith
  have ham_hi : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.123 * T.frakA k := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA2w hκ.le; linarith
  have hfk : 0 < T.frakA k := hfpos k le_rfl
  have hampos : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := lt_of_lt_of_le (by positivity) ham_lo
  have hlo3 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hampos ham_hi (by norm_num)
  have hsplit1 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
      Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]; norm_num
  have hψsmall : T'.psi0 (k + 1) ≤ 1.1e-10 := by
    have hθle : T.steerSched (k + 1) ≤ 0.3183 := by
      rcases Nat.lt_or_ge k 2 with h1 | h2
      · have : k = 1 := by omega
        subst this
        have : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
        rw [this]; exact chain_drive_man_budget_aux_sqrt2.2
      · obtain ⟨fA, ρ, hG, -, -, hθ⟩ := TowerEstimates.TowerData.schedule_prefix T k hSR
        obtain ⟨-, -, -, -, h5, -⟩ := Schedule.steer_small_facts_aux fA ρ hG
        rw [← hθ (k + 1) le_rfl]; exact (h5 k h2).trans (by norm_num)
    have hak : (2.8e28 : ℝ) ≤ T.frakA k := by
      have hmono : ∀ n, 1 ≤ n → n ≤ k → T.frakA 1 ≤ T.frakA n := by
        intro n hn1 hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_zero_or_pos m with hm0 | hm1
          · subst hm0; exact le_rfl
          · have hprev := ih hm1 (by omega)
            have hstep := hgrow (m + 1) hn (by omega)
            rw [Nat.add_sub_cancel] at hstep
            have hmpos := hfpos m (by omega)
            nlinarith only [hprev, hstep, hmpos]
      exact hA1.trans (hmono k hk le_rfl)
    have h3 : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
        (0.999 * 2.8e28 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (by norm_num)
      have : 0.999 * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
        have := mul_le_mul_of_nonneg_right he999 hfk.le; linarith
      nlinarith
    have hnum : (0.999 * 2.8e28 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 3.3e-10 := by cega
    rw [hψeq]
    calc T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ))
        ≤ 0.3183 * 3.3e-10 :=
          mul_le_mul hθle (h3.trans hnum) (Real.rpow_nonneg hampos.le _) (by norm_num)
      _ ≤ 1.1e-10 := by norm_num
  obtain ⟨hab1, -⟩ := habs
  obtain ⟨hε0, hε1⟩ := hab1 k le_rfl
  have hSched : T.psi0Sched (k + 1) ≤ Real.exp 0.041 * T'.psi0 (k + 1) := by
    have hS : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by rfl
    rw [hS, hψeq]
    have h := mul_le_mul_of_nonneg_left hlo3 hθk
    rw [hsplit1] at h
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h0 : 0 ≤ T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hθk (Real.rpow_nonneg hfk.le _)
    calc T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ))
        = Real.exp 0.041 * (T.steerSched (k + 1) *
          (Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)))) := by
          grind
      _ ≤ Real.exp 0.041 * (T.steerSched (k + 1) *
          (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hεk : e ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2 := by
    rw [he]
    refine hε1.trans ?_
    have h1 : Real.exp (-0.05) * T.psi0Sched (k + 1) ≤
        Real.exp (-0.05) * (Real.exp 0.041 * T'.psi0 (k + 1)) :=
      mul_le_mul_of_nonneg_left hSched (Real.exp_pos _).le
    have h2 : Real.exp (-0.05) * (Real.exp 0.041 * T'.psi0 (k + 1)) ≤ T'.psi0 (k + 1) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : Real.exp (-0.05 + 0.041) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      exact mul_le_of_le_one_left hψ0'.le this
    have h0 : 0 ≤ Real.exp (-0.05) * T.psi0Sched (k + 1) := by
      have hS : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by rfl
      rw [hS]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hθk (Real.rpow_nonneg hfk.le _))
    have h3 := h1.trans h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h3 2) (by norm_num)
  exact ⟨⟨hψ0', hψsmall⟩, ⟨by rw [he]; exact hε0, hεk⟩, hψeq⟩

/-- From stage `2` on the child's tilt is at most `1.1e-10` and the parent's jet error at most
`2.7e-4 psi0^2`. -/
theorem chain_drive_man_budget_aux_link2 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    (0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1.1e-10) ∧
    (0 ≤ T'.epsJ Cε k ∧ T'.epsJ Cε k ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2) ∧
    T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
      (-(1 / 3 : ℝ)) := by
  obtain ⟨hκ, hk, -, ht0D, -, htst, -, -, -, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hθb, hfrak, -, hnew, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hD.state.1.t_mono
  refine psi0_next_small_of_stage Cε T T' k _ hk hD.state.1.toStateCore hD.state.1.Aflat_pos
    (TowerEstimates.TowerData.schedule_sizes T k Cg hD.state).2.2.2.2.2.2.2.2.2.1
      hD.base.normalisation
    (fun i hi ↦ (hfrak i hi).2.2) (hθb (k + 1) le_rfl).1
      ⟨(hlay k le_rfl).1, (hlay k le_rfl).2.1⟩ (hnew hms).1
    ⟨((hrec (T'.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.manStart (k + 1))
      ⟨ht0D.le, le_rfl⟩, ?_⟩
    hD.abs10 ?_
  · change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
    rw [hrun.2.2.1, (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 (hms.trans htst)).1]; rfl
  · unfold TowerData.epsJ TowerData.gaugeJ
    rw [ite_eq_right (by omega), ite_eq_right (by omega), (hscal1 k le_rfl).2.2.2.1,
        (hrun.1.params k le_rfl).1]

/-- The windows used by the budget: the parent's background gradient is at most the summed older
gradients, the older flat values sum to at most `(1 + 2e-10) Aflat (k - 1)`, and
`Aflat k ≥ 2.8e23 Aflat (k - 1)`. -/
theorem chain_drive_man_budget_aux_windows {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (u : ℝ) (hu : u ∈ Icc (T.t k) ts) :
    (∀ i, i < k → |T'.Omega i u| ≤ 2.63 * T'.sigmaFlat i) ∧
    |T'.Omega k u| ≤ 3.3 * T'.sigmaFlat k ∧
    (Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k u ∧
        T'.Agrad k u ≤ Real.exp 0.123 * T'.Aflat k) ∧
    (∀ i, i < k → 0 ≤ T'.Agrad i u ∧ T'.Agrad i u ≤ Real.exp 0.123 * T'.Aflat i) ∧
    ‖T'.Glt k u‖ ≤ ∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u ∧
    (∑ i ∈ Finset.range k, T'.Aflat i) ≤ (1 + 2e-10) * T'.Aflat (k - 1) ∧
        2.8e23 * T'.Aflat (k - 1) ≤ T'.Aflat k ∧
    (∀ i, i ≤ k → 0 < T'.Aflat i) := by
  obtain ⟨hκ, hk, _, _, _, _, _, _, _, hlay, -, -, hψk, _, -, _, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hSC, -, hSJ⟩ := hrec u hu
  obtain ⟨-, -, -, -, -, _, _⟩ := chain_drive_man_budget_aux_expnum
  have hti : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht' : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (hlay i hi).2.2.1
  have ht'le : ∀ i, i ≤ k → T'.t i ≤ u := fun i hi ↦ by
    rw [ht' i hi]; exact (hti i k hi le_rfl).trans hu.1
  have htIn'le : ∀ i, i ≤ k + 1 → ∀ v, T.t (i - 1) ≤ v → T'.tIn i ≤ v := fun i hi v hv ↦ by
    change T'.t (i - 1) ≤ v; rw [ht' (i - 1) (by omega)]; exact hv
  have hgradw : ∀ i, i < k → ∀ v, T.t i ≤ v → v ≤ u →
      Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad i v / T'.Aflat i ∧ T'.Agrad i v / T'.Aflat i ≤
        Real.exp 0.123 := by
    intro i hi v hv hvu
    have hmem : v ∈ Icc (T'.tIn i) u :=
      ⟨htIn'le i (by omega) v ((hti (i - 1) i (by omega) (by omega)).trans hv), hvu⟩
    have hg : T'.t i ≤ v := by rw [ht' i hi.le]; exact hv
    rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
    · exact (hSC.1 i hi2).grad v hmem hg
    · exact (hSC.2.1 i (by omega)).grad v hmem hg
  have hAf : ∀ i, i ≤ k → 0 < T'.Aflat i := fun i hi ↦ (hlay i hi).1
  have hW1 : ∀ i, i < k → |T'.Omega i u| ≤ 2.63 * T'.sigmaFlat i := by
    intro i hi
    have hAfi := hAf i hi.le
    obtain ⟨-, hg2⟩ :=
      hgradw i hi (T'.t (i + 1))
          (by rw [ht' (i + 1) (by omega)]; exact hti i (i + 1) (by omega) (by omega))
      (ht'le (i + 1) (by omega))
    rw [div_le_iff₀ hAfi] at hg2
    have hσS2 : T'.sigmaS2 i ≤ Real.exp 0.0615 * T'.sigmaFlat i := by
      unfold TowerData.sigmaS2 TowerData.sigmaFlat
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 hκ.le)
      rw [show κ * (Real.exp 0.123 * T'.Aflat i) = Real.exp 0.123 * (κ * T'.Aflat i) by ring,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
        show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
      exact h
    have hσpos : 0 < T'.sigmaS2 i := by
      unfold TowerData.sigmaS2
      refine Real.sqrt_pos.2 (mul_pos hκ ?_)
      obtain ⟨hg1, -⟩ :=
        hgradw i hi (T'.t (i + 1))
            (by rw [ht' (i + 1) (by omega)]; exact hti i (i + 1) (by omega) (by omega))
        (ht'le (i + 1) (by omega))
      rw [le_div_iff₀ hAfi] at hg1
      exact lt_of_lt_of_le (by positivity) hg1
    have hcl : T'.clock i u ∈ Icc (2.12 : ℝ) 2.467 := by
      have hmem : u ∈ Icc (T'.tIn i) u :=
        ⟨htIn'le i (by omega) u ((hti (i - 1) k (by omega) le_rfl).trans hu.1), le_rfl⟩
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).clock u hmem (ht'le (i + 1) (by omega))
      · exact (hSC.2.1 i (by omega)).clock u hmem (ht'le (i + 1) (by omega))
    have heq : T'.Omega i u = T'.clock i u * T'.sigmaS2 i := by
      unfold TowerData.clock; rw [div_mul_cancel₀ _ hσpos.ne']
    have hσf : 0 ≤ T'.sigmaFlat i := Real.sqrt_nonneg _
    obtain ⟨-, -, -, he615, -⟩ := chain_drive_man_budget_aux_expnum
    rw [heq, abs_mul, abs_of_pos hσpos, abs_of_nonneg (by linarith [hcl.1])]
    calc T'.clock i u * T'.sigmaS2 i ≤ 2.467 * (Real.exp 0.0615 * T'.sigmaFlat i) :=
          mul_le_mul hcl.2 hσS2 hσpos.le (by norm_num)
      _ ≤ 2.63 * T'.sigmaFlat i := by nlinarith
  have hW2 : |T'.Omega k u| ≤ 3.3 * T'.sigmaFlat k :=
    (hSC.2.2.1 k hk le_rfl).1.Omega_le u
      ⟨htIn'le k (by omega) u ((hti (k - 1) k (by omega) le_rfl).trans hu.1), le_rfl⟩
      (ht'le k le_rfl)
  have hW3 : Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k u ∧
      T'.Agrad k u ≤ Real.exp 0.123 * T'.Aflat k := by
    obtain ⟨h1, h2⟩ := hSC.2.2.2.2.1 u ⟨hu.1, le_rfl⟩
    have hAfk := hAf k le_rfl
    rw [le_div_iff₀ hAfk] at h1; rw [div_le_iff₀ hAfk] at h2
    exact ⟨h1, h2⟩
  have hW4 : ∀ i, i < k → 0 ≤ T'.Agrad i u ∧ T'.Agrad i u ≤ Real.exp 0.123 * T'.Aflat i := by
    intro i hi
    obtain ⟨-, h2⟩ := hgradw i hi u ((hti i k hi.le le_rfl).trans hu.1) le_rfl
    rw [div_le_iff₀ (hAf i hi.le)] at h2
    exact ⟨by unfold TowerData.Agrad; positivity, h2⟩
  have hW5 : ‖T'.Glt k u‖ ≤ ∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u := by
    have hJ : ∀ i, i ≤ k → SiteJetBounds T' (T'.epsJ Cε) i u := hSJ
    have hTh : (T'.bg k u).Th u = fun x ↦ ∑ i ∈ Finset.range k, T'.θL i u x := by
      funext x; change T'.Thlt k (min u u) x = _; rw [min_self]; rfl
    have hdiff : ∀ i ∈ Finset.range k, DifferentiableAt ℝ (T'.θL i u) 0 := fun i hi ↦
      (hJ i (Finset.mem_range.1 hi).le).diffθ
    have hpd : ∀ j : Fin 2, pd j (fun x ↦ ∑ i ∈ Finset.range k, T'.θL i u x) 0 =
        ∑ i ∈ Finset.range k, pd j (T'.θL i u) 0 := by
      intro j
      change fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range k, T'.θL i u x) 0 (e j) = _
      rw [fderiv_fun_sum hdiff, sum_apply]
      rfl
    have hG : T'.Glt k u = ∑ i ∈ Finset.range k,
        ((pd 0 (T'.θL i u) 0) • e 0 + (pd 1 (T'.θL i u) 0) • e 1) := by
      unfold TowerData.Glt Layer.Background.G
      rw [hTh, hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    rw [hG]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hik : i ≤ k := (Finset.mem_range.1 hi).le
    have h := (hJ i hik).theta
    have hA : T'.Agrad i u = ‖T'.Theta i u • T'.xi i u‖ := by
      unfold TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
    have hn := norm_sub_norm_le ((pd 0 (T'.θL i u) 0) • e 0 + (pd 1 (T'.θL i u) 0) • e 1)
        (T'.Theta i u • T'.xi i u)
    rw [← hA] at hn
    linarith
  obtain ⟨hsum, -⟩ := one_le_aflat_child_tk_aux_geom T k hD.state (k - 1) (by omega)
  obtain ⟨-, -, hρm, -, -, -⟩ := chain_drive_man_budget_aux_sched T k hD.state hD.base hk
  have hAfeq : ∀ i, i ≤ k → T'.Aflat i = T.Aflat i := fun i hi ↦ (hlay i hi).2.1
  have hW6a : ∑ i ∈ Finset.range k, T'.Aflat i ≤ (1 + 2e-10) * T'.Aflat (k - 1) := by
    have hsplit : ∑ i ∈ Finset.range k, T'.Aflat i = (∑ i ∈ Finset.range (k - 1), T'.Aflat i) +
        T'.Aflat (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
    rw [hsplit, hAfeq (k - 1) (by omega)]
    have : ∑ i ∈ Finset.range (k - 1), T'.Aflat i = ∑ i ∈ Finset.range (k - 1), T.Aflat i :=
      Finset.sum_congr rfl fun i hi ↦ hAfeq i (by have := Finset.mem_range.1 hi; omega)
    rw [this]; linarith
  have hW6b : 2.8e23 * T'.Aflat (k - 1) ≤ T'.Aflat k := by
    rw [hAfeq (k - 1) (by omega), hAfeq k le_rfl]
    obtain ⟨hρ, _⟩ := hρm k hk le_rfl
    have hAk1 : 0 < T.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
    have h : T.Aflat k = T.Aflat (k - 1) * T.rho k := by
      unfold TowerData.rho; field_simp
    rw [h]; nlinarith
  exact ⟨hW1, hW2, hW3, hW4, hW5, hW6a, hW6b, hAf⟩

end Tower
end BoussinesqBlowup
