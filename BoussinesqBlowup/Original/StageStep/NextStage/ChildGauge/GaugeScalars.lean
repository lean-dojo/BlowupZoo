/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.StageStep.Landing.Prefix
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

import BoussinesqBlowup.Original.StageStep.NextStage.DriveWindow
public import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget
import CAS.CEGA

/-!
# The child's gauge scalars and the strain of the stage

The frequency, the gauge and the other scalars of the child layer clear the thresholds of section 4
(`child_gauge_scalars`), from the ladder of scales, the parked parent and the child's scheduled
steering. The strain felt by the child on the stage is at most `2.2 + 5.7 / psi0 (k + 1)`
(`stage_strain_bound`), from the strain of the older layers and the parent's vorticity integrated
over the stage. It ends with `StateNextInputs`, everything the next state is assembled from.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- For `Λ ≥ 0`, `log N = Λ / (m0 + β)`, so `log N ≥ 8 β Λ` and `N > 0`, the first link of the
frequency chain (9.12) of the book. -/
theorem child_gauge_scalars_aux_logN (p : LayerParams) (hΛ : 0 ≤ p.Λ) :
    Real.log p.N = p.Λ / (p.m0 + p.β) ∧ 8 * p.β * p.Λ ≤ Real.log p.N ∧ 0 < p.N := by
  have hβ := p.β_pos
  have hlog : Real.log p.N = p.Λ / (p.m0 + p.β) := by unfold LayerParams.N; rw [Real.log_exp]
  refine ⟨hlog, ?_, by unfold LayerParams.N; exact Real.exp_pos _⟩
  have hq := SolutionConstruction.Escalation.esc_available_q_aux p.β hβ p.β_le
  have hm0 : SolutionConstruction.Escalation.m0 p.β = p.m0 := rfl
  unfold SolutionConstruction.Escalation.qβ at hq
  rw [hm0] at hq
  have hD : 0 < (p.m0 : ℝ) + p.β := by positivity
  rw [hlog, le_div_iff₀ hD]
  rw [le_div_iff₀ hD] at hq
  have h1 : 8 * p.β * ((p.m0 : ℝ) + p.β) ≤ 1 := by nlinarith
  nlinarith

/-- Consequences of the explicit condition `32 log (1/β) + 80 ≤ β L`: `L ≥ 6400`, `1/β ≤ L/80`,
`16 log L ≤ β L` and the other size bounds used for the gauge. -/
theorem child_gauge_scalars_aux_abs14 (β L : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (h : 32 * Real.log (1 / β) + 80 ≤ β * L) :
    6400 ≤ L ∧ 1 / β ≤ L / 80 ∧ 16 * Real.log L ≤ β * L ∧ Real.exp 30 ≤ L ^ (4 : ℝ) ∧
      Real.log 10 + 2 * Real.log L ≤ 2 * (β * L) ∧ 1 ≤ L := by
  have hib : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
  have hlb : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by linarith)
  have h80 : 80 ≤ β * L := by linarith
  have hL : 6400 ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  refine ⟨hL, ?_, ?_, ?_, ?_, hL1⟩
  · rw [div_le_div_iff₀ hβ (by norm_num)]; linarith
  · have hy : 0 < β * L := by positivity
    have hsplit : Real.log L = Real.log (β * L) + Real.log (1 / β) := by cas
    have h32 : Real.log (β * L) ≤ β * L / 32 + Real.log 32 - 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < β * L / 32 by positivity)
      rw [Real.log_div hy.ne' (by norm_num)] at this; linarith
    have hl32 : Real.log 32 ≤ 3.5 := by cega
    rw [hsplit]; nlinarith
  · have he : Real.exp 8 ≤ 6400 := by cega
    calc Real.exp 30 ≤ Real.exp 32 := Real.exp_le_exp.2 (by norm_num)
      _ = Real.exp 8 ^ (4 : ℝ) := by rw [← Real.exp_mul]; norm_num
      _ ≤ L ^ (4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le (he.trans hL) (by norm_num)
  · have h10 : Real.log 10 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    have h16 : 16 * Real.log L ≤ β * L := by
      have hy : 0 < β * L := by positivity
      have hsplit : Real.log L = Real.log (β * L) + Real.log (1 / β) := by cas
      have h32 : Real.log (β * L) ≤ β * L / 32 + Real.log 32 - 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < β * L / 32 by positivity)
        rw [Real.log_div hy.ne' (by norm_num)] at this; linarith
      have hl32 : Real.log 32 ≤ 3.5 := by cega
      rw [hsplit]; nlinarith
    linarith

/-- For `L ≥ 1`, `X ≤ L^a` and `a ≤ C` give `X ≤ L^C`. -/
private theorem child_gauge_scalars_aux_mono (L a C X : ℝ) (hL : 1 ≤ L) (ha : a ≤ C)
    (hX : X ≤ L ^ a) :
    X ≤ L ^ C := by
  exact hX.trans (Real.rpow_le_rpow_of_exponent_le hL ha)

/-- `|log κ| ≤ 30` gives `κ ≤ e^30` and `κ⁻¹ ≤ e^30`. -/
theorem child_gauge_scalars_aux_kappa {κ : ℝ} (hκ : 0 < κ) (hlog : |Real.log κ| ≤ 30) :
    κ ≤ Real.exp 30 ∧ κ⁻¹ ≤ Real.exp 30 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hlog
  constructor
  · calc κ = Real.exp (Real.log κ) := (Real.exp_log hκ).symm
      _ ≤ Real.exp 30 := Real.exp_le_exp.2 h2
  · calc κ⁻¹ = Real.exp (-Real.log κ) := by rw [Real.exp_neg, Real.exp_log hκ]
      _ ≤ Real.exp 30 := Real.exp_le_exp.2 (by linarith)

/-- `e^30 ≤ 1.1e13`. -/
theorem child_gauge_scalars_aux_e30 : Real.exp 30 ≤ 1.1e13 := by cega

/-- The ladder of scales at stage `k`: `frakA 0 = 1e5`, all `frakA i ≥ 1e5`, `Aflat k ≤ rho k^2`,
and the rates `sigmaFlat` separate by at least `1e5`. -/
theorem child_gauge_scalars_aux_ladder {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (hB : T.BaseOK) (hlog : |Real.log κ| ≤ 30) :
    T.frakA 0 = 1e5 ∧ (∀ i, i ≤ k → 1e5 ≤ T.frakA i ∧ 0 < T.Aflat i) ∧
    T.frakA k = T.frakA (k - 1) * T.rho k ∧ (1e10 : ℝ) ≤ T.rho k ∧
    T.frakA (k - 1) ≤ T.rho k ^ (0.4 : ℝ) ∧ T.frakA k ≤ T.rho k ^ (1.4 : ℝ) ∧
    T.Aflat k ≤ T.rho k ^ 2 ∧
    Real.sqrt 1e5 ≤ T.sigmaFlat (k - 1) ∧ T.sigmaFlat (k - 1) * 1e5 ≤ T.sigmaFlat k ∧
    0 < T.sigmaFlat (k - 1) ∧ T.sigmaFlat k ^ 2 = T.frakA k ∧ T.sigmaFlat (k - 1) ^ 2 =
      T.frakA (k - 1) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hR := hS.1
  have hApos := hR.Aflat_pos
  obtain ⟨hAc, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T k hR.toStateCore
  have hA0 : T.Aflat 0 = T.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T
  have hfr : ∀ i, T.frakA i = κ * T.Aflat i := fun i ↦ rfl
  have hf0 : T.frakA 0 = 1e5 := by rw [hfr, hA0, hB.normalisation]
  have hfi : ∀ i, i ≤ k → 1e5 ≤ T.frakA i ∧ 0 < T.Aflat i := by
    intro i hi
    refine ⟨?_, hApos i hi⟩
    have h := hAc 0 i (Nat.zero_le _) hi
    have h10 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (i - 0) := one_le_pow₀ (by norm_num)
    rw [hfr, ← hf0, hfr]
    have := hApos 0 (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h hκ.le,
        mul_le_mul_of_nonneg_left h10 (mul_pos hκ this).le]
  have hAk1 := hApos (k - 1) (by omega)
  have hAk := hApos k le_rfl
  have hrho : T.rho k = T.Aflat k / T.Aflat (k - 1) := rfl
  have hAeq : T.Aflat k = T.Aflat (k - 1) * T.rho k := by rw [hrho]; field_simp
  have hfeq : T.frakA k = T.frakA (k - 1) * T.rho k := by rw [hfr, hfr, hAeq]; ring
  have hρ10 : (1e10 : ℝ) ≤ T.rho k := hR.S7_rho k hk le_rfl
  have hρpos : 0 < T.rho k := by linarith
  have hρ1 : 1 ≤ T.rho k := by linarith
  obtain ⟨_, hκie⟩ := child_gauge_scalars_aux_kappa hκ hlog
  have he30 := child_gauge_scalars_aux_e30
  have hf1 : 1 ≤ T.frakA (k - 1) := by linarith [(hfi (k - 1) (by omega)).1]
  have hstep : T.frakA (k - 1) ≤ T.rho k ^ (0.4 : ℝ) ∧ T.Aflat (k - 1) ≤ T.rho k := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      subst hk1'
      have hρ1' : (2.8e23 : ℝ) ≤ T.rho 1 := by
        have := hR.S7_rho1; rw [hB.normalisation] at this; norm_num at this ⊢; exact this
      simp only [Nat.sub_self]
      refine ⟨?_, ?_⟩
      · rw [hf0]
        have h5 : ((1e5 : ℝ)) ^ (5 : ℕ) ≤ (T.rho 1 ^ (0.4 : ℝ)) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast (T.rho 1 ^ (0.4 : ℝ)), ← Real.rpow_mul hρpos.le]
          norm_num; nlinarith
        exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hρpos.le _) (by norm_num)).1 h5
      · rw [hA0]
        have : T.base.A0 = 1e5 * κ⁻¹ := by field_simp; rw [mul_comm]; exact hB.normalisation
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hκie (by norm_num : (0 : ℝ) ≤ 1e5)]
    · have hgap := hR.S7_gap k hk2 le_rfl
      have hexp : (2.5 : ℝ) ≤ 2.5 + 3.17 * ((k : ℝ) - 2) := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        nlinarith
      have h67 : (1 : ℝ) ≤ Real.exp 67 := Real.one_le_exp (by norm_num)
      have hpow : T.frakA (k - 1) ^ (2.5 : ℝ) ≤ T.rho k := by
        have h1 : T.frakA (k - 1) ^ (2.5 : ℝ) ≤ T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hf1 hexp
        have h2 : T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) ≤
            Real.exp 67 * T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) h67
        linarith
      refine ⟨?_, ?_⟩
      · calc T.frakA (k - 1) = (T.frakA (k - 1) ^ (2.5 : ℝ)) ^ (0.4 : ℝ) := by
              rw [← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ T.rho k ^ (0.4 : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hpow (by norm_num)
      · have hA : T.Aflat (k - 1) = T.frakA (k - 1) * κ⁻¹ := by rw [hfr]; field_simp
        have h1 : T.frakA (k - 1) ≤ T.frakA (k - 1) ^ (2.5 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (T.frakA (k - 1))]
          exact Real.rpow_le_rpow_of_exponent_le hf1 (by norm_num)
        have h2 : Real.exp 30 ≤ Real.exp 67 := Real.exp_le_exp.2 (by norm_num)
        have h3 : T.frakA (k - 1) ^ (2.5 : ℝ) ≤ T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hf1 hexp
        rw [hA]
        calc T.frakA (k - 1) * κ⁻¹ ≤ T.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) * Real.exp 67 :=
              mul_le_mul (h1.trans h3) (hκie.trans h2) (inv_pos.2 hκ).le
                (Real.rpow_nonneg (by linarith) _)
          _ ≤ T.rho k := by rw [mul_comm]; exact hgap
  obtain ⟨hst1, hst2⟩ := hstep
  have hf14 : T.frakA k ≤ T.rho k ^ (1.4 : ℝ) := by
    rw [hfeq, show (1.4 : ℝ) = 0.4 + 1 by norm_num, Real.rpow_add hρpos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hst1 hρpos.le
  have hA2 : T.Aflat k ≤ T.rho k ^ 2 := by nlinarith
  have hσsq : ∀ i, i ≤ k → T.sigmaFlat i ^ 2 = T.frakA i := fun i hi ↦
    Real.sq_sqrt (mul_pos hκ (hApos i hi)).le
  have hσpos : ∀ i, i ≤ k → 0 < T.sigmaFlat i :=
    fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hApos i hi))
  have hσ0 : T.sigmaFlat 0 = Real.sqrt 1e5 := by
    unfold TowerData.sigmaFlat; rw [hA0, hB.normalisation]
  have hσlo : Real.sqrt 1e5 ≤ T.sigmaFlat (k - 1) := by
    rw [← hσ0]; exact hσmono 0 (k - 1) (by omega) (by omega)
  have hσstep : T.sigmaFlat (k - 1) * 1e5 ≤ T.sigmaFlat k := by
    have h := hAc (k - 1) k (by omega) le_rfl
    rw [show k - (k - 1) = 1 by omega, pow_one] at h
    have h2 : (T.sigmaFlat (k - 1) * 1e5) ^ 2 ≤ T.sigmaFlat k ^ 2 := by
      rw [mul_pow, hσsq (k - 1) (by omega), hσsq k le_rfl, hfr, hfr]; nlinarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg (hσpos (k - 1) (by omega)).le (by norm_num) : 0 ≤
        T.sigmaFlat (k - 1) * 1e5) (hσpos k le_rfl).le
      (by norm_num)).1 h2
  exact ⟨hf0, hfi, hfeq, hρ10, hst1, hf14, hA2, hσlo, hσstep,
      hσpos (k - 1) (by omega), hσsq k le_rfl,
    hσsq (k - 1) (by omega)⟩

/-- The parked parent: `Aflat k = N k^β |ξ_k|` with `|ξ_k| ≥ 1`, the tilt `psi0 k ∈ (0, 0.0069]`,
and `log N k = Λ_k / (m0 + β)`. -/
theorem child_gauge_scalars_aux_parked {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (hB : T.BaseOK) :
    0 < T.N k ∧ T.N k = (T.P k).N ∧
    T.Aflat k = T.N k ^ (T.P k).β * ‖T.xiN k (T.t k)‖ ∧ 1 ≤ ‖T.xiN k (T.t k)‖ ∧
    T.N k ^ (T.P k).β ≤ T.Aflat k ∧ 0 < T.psi0 k ∧ T.psi0 k ≤ 0.0069 ∧
    Real.log (T.N k) = (T.P k).Λ / ((T.P k).m0 + (T.P k).β) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hR := hS.1
  have hk0 : k ≠ 0 := by omega
  have hNk : T.N k = (T.P k).N := by simp [TowerData.N, hk0]
  have hNpos : 0 < T.N k := by rw [hNk]; unfold LayerParams.N; exact Real.exp_pos _
  have hN0 : 0 < T.base.N0 := by
    have h1 := hB.N0_ge
    rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hNall : ∀ i, 0 < T.N i := fun i ↦ by
    unfold TowerData.N; split
    · exact hN0
    · exact Real.exp_pos _
  obtain ⟨tv, -, -, -, -, -, -, hexpΛ⟩ := hS.2.birth k hk le_rfl
  obtain ⟨hψpos, hψle, -, -⟩ := (TowerEstimates.TowerData.schedule_sizes T k Cg hS).1 k hk le_rfl
  have hramp : T.ramp k (T.t k) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hR.ramp_end k hk le_rfl
    have hNp := hNall (k - 1)
    have hdt : (T.N (k - 1))⁻¹ ≤ T.t k - T.tIn k := by linarith
    calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by field_simp
      _ ≤ T.N (k - 1) * (T.t k - T.tIn k) := mul_le_mul_of_nonneg_left hdt hNp.le
  set p := T.P k
  have hβ := p.β_pos
  have hD : 0 < (p.m0 : ℝ) + p.β := by positivity
  have hexpN : Real.exp p.Λ = p.N ^ ((p.m0 : ℝ) + p.β) := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hD.ne']
  have hTheta : |T.Theta k (T.t k)| = T.N k ^ (p.β - 1) := by
    unfold TowerData.Theta
    rw [ite_eq_right hk0, hramp, one_mul, abs_mul, show |TowerData.sgnAmp| =
        1 by norm_num [TowerData.sgnAmp], one_mul,
      ← hexpΛ, hexpN, hNk]
    unfold LayerParams.thetaSeed
    have hNp : 0 < p.N := p.N_pos
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNp.le _) (Real.rpow_nonneg hNp.le _)),
      ← Real.rpow_add hNp]
    congr 1; ring
  have hAf : T.Aflat k = T.N k ^ p.β * ‖T.xiN k (T.t k)‖ := by
    change |T.Theta k (T.t k)| * ‖T.N k • T.xiN k (T.t k)‖ = _
    rw [hTheta, norm_smul, Real.norm_of_nonneg hNpos.le, ← mul_assoc]
    congr 1
    rw [show p.β = (p.β - 1) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]; ring_nf
  have hxi : 1 ≤ ‖T.xiN k (T.t k)‖ := by
    have hW := (hR.W3_stretch k hk le_rfl).1
    by_contra h; push Not at h
    have : T.psi0 k * ‖T.xiN k (T.t k)‖ < 0.0069 * 1 :=
      calc T.psi0 k * ‖T.xiN k (T.t k)‖ ≤ 0.0069 * ‖T.xiN k (T.t k)‖ :=
            mul_le_mul_of_nonneg_right hψle (norm_nonneg _)
        _ < 0.0069 * 1 := by nlinarith
    linarith
  refine ⟨hNpos, hNk, hAf, hxi, ?_, hψpos, hψle, ?_⟩
  · rw [hAf]; nlinarith [Real.rpow_nonneg hNpos.le p.β]
  · rw [hNk]; unfold LayerParams.N; rw [Real.log_exp]

/-- The child's scheduled steering is positive, its scheduled tilt is at most `0.0069`, and
`frakA k^(1/3) / steer ≤ 3.15 rho k^(1/2)`. -/
private theorem child_gauge_scalars_aux_steer {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (hB : T.BaseOK) (hlog : |Real.log κ| ≤ 30) :
    0 < T.steerSched (k + 1) ∧ T.psi0Sched (k + 1) ≤ 0.0069 ∧ 0 < T.frakA k ∧
    (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (1 / 3 : ℝ) ≤ 3.15 * T.rho k ^ (1 / 2 : ℝ) ∧
    T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨_, hfi, hfeq, hρ10, hst1, hf14, -⟩ :=
    child_gauge_scalars_aux_ladder Cg T k hk hS hB hlog
  obtain ⟨hψSpos, hψSle⟩ :=
    (TowerEstimates.TowerData.schedule_sizes T k Cg hS).2.1 (k + 1) (by omega) le_rfl
  have hfk : 0 < T.frakA k := by linarith [(hfi k le_rfl).1]
  have hρpos : 0 < T.rho k := by linarith
  have hψS : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by rfl
  have hθpos : 0 < T.steerSched (k + 1) := by
    rw [hψS] at hψSpos
    exact pos_of_mul_pos_left hψSpos (Real.rpow_nonneg hfk.le _)
  refine ⟨hθpos, hψSle, hfk, ?_, hψS⟩
  have hsdef : T.steerSched (k + 1) = Schedule.steerR T.frakA T.rho (k + 1) := rfl
  rw [hsdef]
  unfold Schedule.steerR
  split_ifs with h2
  · have hk1 : k = 1 := by omega
    subst hk1
    have hs2 : Real.sqrt 2 ≤ 1.4143 := by cas
    have hinv : (0.45 / Real.sqrt 2)⁻¹ ≤ 3.143 := by cega
    have hρ1 : 1 ≤ T.rho 1 := by linarith
    have ha : T.frakA 1 ^ (1 / 3 : ℝ) ≤ T.rho 1 ^ (1 / 2 : ℝ) :=
      calc T.frakA 1 ^ (1 / 3 : ℝ) ≤ (T.rho 1 ^ (1.4 : ℝ)) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hfk.le hf14 (by norm_num)
        _ = T.rho 1 ^ ((1.4 : ℝ) * (1 / 3)) := by rw [← Real.rpow_mul hρpos.le]
        _ ≤ T.rho 1 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
    calc (0.45 / Real.sqrt 2)⁻¹ * T.frakA 1 ^ (1 / 3 : ℝ) ≤ 3.143 * T.rho 1 ^ (1 / 2 : ℝ) :=
          mul_le_mul hinv ha (Real.rpow_nonneg hfk.le _) (by norm_num)
      _ ≤ 3.15 * T.rho 1 ^ (1 / 2 : ℝ) := by nlinarith [Real.rpow_nonneg hρpos.le (1 / 2 : ℝ)]
  · rw [Nat.add_sub_cancel]
    have hρh : 0 < T.rho k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
    have hneg : T.rho k ^ (-(1 / 2 : ℝ)) = (T.rho k ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hρpos.le _
    rw [hneg]
    have : (55.2 * T.frakA k ^ (1 / 3 : ℝ) * (T.rho k ^ (1 / 2 : ℝ))⁻¹)⁻¹ *
        T.frakA k ^ (1 / 3 : ℝ) =
        T.rho k ^ (1 / 2 : ℝ) / 55.2 := by
      field_simp
    rw [this, div_le_iff₀ (by norm_num)]
    nlinarith

/-- The child's tilt lies in `(0, 1/100]`, and its inverse is at most `e^0.041` times the scheduled
value. -/
private theorem child_gauge_scalars_aux_psi0 {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hκ : 0 < κ)
    (hsteer : (T'.P (k + 1)).steer = T.steerSched (k + 1))
    (haPrev : (T'.P (k + 1)).aPrev = κ * T'.Agrad k (T'.manStart (k + 1)))
    (hAf : T'.Aflat k = T.Aflat k)
    (hwin : Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k (T'.manStart (k + 1)) ∧
      T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.123 * T'.Aflat k)
    (hθ : 0 < T.steerSched (k + 1)) (hψS : T.psi0Sched (k + 1) ≤ 0.0069) (hfk : 0 < T.frakA k)
    (hψSdef : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ))) :
    0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1 / 100 ∧
    (T'.psi0 (k + 1))⁻¹ ≤ Real.exp 0.041 *
      ((T.steerSched (k + 1))⁻¹ * T.frakA k ^ (1 / 3 : ℝ)) := by
  have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAf]; rfl
  set a := (T'.P (k + 1)).aPrev
  have hlo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ a := by
    rw [haPrev, hfr]; nlinarith [hwin.1, Real.exp_pos (-(1e-6 : ℝ))]
  have hhi : a ≤ Real.exp 0.123 * T.frakA k := by
    rw [haPrev, hfr]; nlinarith [hwin.2, Real.exp_pos (0.123 : ℝ)]
  have hlopos : 0 < Real.exp (-(1e-6 : ℝ)) * T.frakA k := mul_pos (Real.exp_pos _) hfk
  have hapos : 0 < a := lt_of_lt_of_le hlopos hlo
  have hψ : T'.psi0 (k + 1) = T.steerSched (k + 1) * a ^ (-(1 / 3 : ℝ)) := by
    change (T'.P (k + 1)).psi0 = _; unfold LayerParams.psi0; rw [hsteer]
  have hψpos : 0 < T'.psi0 (k + 1) := by rw [hψ]; exact mul_pos hθ (Real.rpow_pos_of_pos hapos _)
  refine ⟨hψpos, ?_, ?_⟩
  · have h1 : a ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-(1e-6 : ℝ)) * T.frakA k) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlopos hlo (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul] at h1
    have he : Real.exp (-(1e-6 : ℝ) * -(1 / 3)) ≤ 1.001 := by cega
    rw [hψ]
    calc T.steerSched (k + 1) * a ^ (-(1 / 3 : ℝ))
        ≤ T.steerSched (k + 1) * (Real.exp (-(1e-6 : ℝ) * -(1 / 3)) * T.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hθ.le
      _ = Real.exp (-(1e-6 : ℝ) * -(1 / 3)) * T.psi0Sched (k + 1) := by rw [hψSdef]; ring
      _ ≤ 1.001 * 0.0069 := mul_le_mul he hψS (by rw [hψSdef]; positivity) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  · have hinv : (T'.psi0 (k + 1))⁻¹ = (T.steerSched (k + 1))⁻¹ * a ^ (1 / 3 : ℝ) := by
      rw [hψ, mul_inv, Real.rpow_neg hapos.le, inv_inv]
    have h1 : a ^ (1 / 3 : ℝ) ≤ (Real.exp 0.123 * T.frakA k) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hapos.le hhi (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul] at h1
    have he : Real.exp (0.123 * (1 / 3 : ℝ)) ≤ Real.exp 0.041 := Real.exp_le_exp.2 (by norm_num)
    rw [hinv]
    have hθi : 0 ≤ (T.steerSched (k + 1))⁻¹ := (inv_pos.2 hθ).le
    calc (T.steerSched (k + 1))⁻¹ * a ^ (1 / 3 : ℝ)
        ≤ (T.steerSched (k + 1))⁻¹ * (Real.exp (0.123 * (1 / 3 : ℝ)) * T.frakA k ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hθi
      _ ≤ (T.steerSched (k + 1))⁻¹ * (Real.exp 0.041 * T.frakA k ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hfk.le _)) hθi
      _ = Real.exp 0.041 * ((T.steerSched (k + 1))⁻¹ * T.frakA k ^ (1 / 3 : ℝ)) := by ring

/-- Above the explicit threshold the parent has `κ Aflat k ≤ 1.2e-3 N k^2`, `log N k ≥ 6400` and
`sigmaFlat k ≤ 0.04 N k`. -/
theorem child_gauge_scalars_aux_layerk {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (hB : T.BaseOK)
    (habsE : Tower.AbsExplicit (T.P k).β (Cg (T.P k).β) (T.N k)) :
    κ * T.Aflat k ≤ 1.2e-3 * T.N k ^ 2 ∧ 6400 ≤ Real.log (T.N k) ∧ Real.exp 1 ≤ T.N k ∧
    T.sigmaFlat k ≤ 0.04 * T.N k ∧ 16 * Real.log (Real.log (T.N k)) ≤
      (T.P k).β * Real.log (T.N k) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨hNpos, hNk, hAf, _, -, hψpos, hψle, -⟩ :=
    child_gauge_scalars_aux_parked Cg T k hk hS hB
  have hR := hS.1
  set p := T.P k
  have hβ := p.β_pos
  obtain ⟨h6400, -, h16, -, -, _⟩ :=
    child_gauge_scalars_aux_abs14 p.β (Real.log (T.N k)) hβ p.β_le habsE.abs14
  have hNe : Real.exp 1 ≤ T.N k := by
    rw [← Real.exp_log hNpos]; exact Real.exp_le_exp.2 (by linarith)
  have hNge1 : 1 ≤ T.N k := (Real.one_le_exp (by norm_num)).trans hNe
  obtain ⟨Rk, -, -, Kk, -, hG, -⟩ := hS.2.kin k hk le_rfl
  set Pg := p.gauge (Cg p.β) with hPg
  have hκP : κ ≤ Pg := hG.kappa.2.1
  have hγP : 10 / T.psi0 k ≤ Pg := hG.gammaStar
  have h13 := habsE.abs13
  have hPg' : Tower.gaugeP (Cg p.β) (T.N k) = Pg := by
    rw [hPg]; unfold Tower.gaugeP LayerParams.gauge; rw [hNk]
  rw [hPg'] at h13
  have hxi : ‖T.xiN k (T.t k)‖ ≤ 5.7 / T.psi0 k := by
    rw [le_div_iff₀ hψpos]; have := (hR.W3_stretch k hk le_rfl).2; linarith
  have hκψ : κ * (10 / T.psi0 k) ≤ Pg * Pg := mul_le_mul hκP hγP (by positivity) (hκ.le.trans hκP)
  have hstep : κ * T.Aflat k ≤ 0.57 * (Pg * Pg) * T.N k ^ p.β := by
    rw [hAf]
    calc κ * (T.N k ^ p.β * ‖T.xiN k (T.t k)‖) ≤ κ * (T.N k ^ p.β * (5.7 / T.psi0 k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxi (Real.rpow_nonneg hNpos.le _)) hκ.le
      _ = 0.57 * (κ * (10 / T.psi0 k)) * T.N k ^ p.β := by ring
      _ ≤ 0.57 * (Pg * Pg) * T.N k ^ p.β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκψ (by norm_num))
            (Real.rpow_nonneg hNpos.le _)
  have hP2 : Pg * Pg ≤ 2e-3 * T.N k ^ (p.β / 2) := by
    have hmul : T.N k ^ (-(p.β / 2)) * T.N k ^ (p.β / 2) = 1 := by cas
    calc Pg * Pg = Pg ^ 2 * T.N k ^ (-(p.β / 2)) * T.N k ^
          (p.β / 2) := by rw [mul_assoc, hmul]; ring
      _ ≤ 2e-3 * T.N k ^ (p.β / 2) := mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hNpos.le _)
  have hpow : T.N k ^ (p.β / 2) * T.N k ^ p.β ≤ T.N k ^ (2 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [p.β_le])
  have hmain : κ * T.Aflat k ≤ 1.2e-3 * T.N k ^ 2 := by
    calc κ * T.Aflat k ≤ 0.57 * (Pg * Pg) * T.N k ^ p.β := hstep
      _ ≤ 0.57 * (2e-3 * T.N k ^ (p.β / 2)) * T.N k ^ p.β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (by norm_num))
            (Real.rpow_nonneg hNpos.le _)
      _ = (0.57 * 2e-3) * (T.N k ^ (p.β / 2) * T.N k ^ p.β) := by ring
      _ ≤ (0.57 * 2e-3) * T.N k ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1.2e-3 * T.N k ^ 2 := by rw [Real.rpow_two]; nlinarith [sq_nonneg (T.N k)]
  have hσ : T.sigmaFlat k ≤ 0.04 * T.N k := by
    have hsq : T.sigmaFlat k ^ 2 = κ * T.Aflat k :=
      Real.sq_sqrt (mul_pos hκ (hR.Aflat_pos k le_rfl)).le
    have h2 : T.sigmaFlat k ^ 2 ≤ (0.04 * T.N k) ^ 2 := by rw [hsq]; nlinarith [sq_nonneg (T.N k)]
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) (by norm_num)).1 h2
  exact ⟨hmain, h6400, hNe, hσ, h16⟩

/-- Under the class facts, a time after the manoeuvre start is within `1` of `t k`. -/
private theorem child_gauge_scalars_aux_era {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (hB : T.BaseOK) (hlog : |Real.log κ| ≤ 30)
    (t : ℝ) (hcf : TowerEstimates.TowerData.ClassFacts T' k t) (hms : T'.manStart (k + 1) ≤ t)
    (htk : T'.t k = T.t k)
    (hσ1 : T'.sigmaFlat (k - 1) = T.sigmaFlat (k - 1)) (hσk : T'.sigmaFlat k = T.sigmaFlat k)
    (hψpos : 0 < T'.psi0 (k + 1)) (hψinv : (T'.psi0 (k + 1))⁻¹ ≤ 3.3 * T.rho k ^ (1 / 2 : ℝ)) :
    t - T.t k ≤ 1 := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨-, -, hfeq, hρ10, -, -, -, hσlo, -, hσpos, hσksq, hσ1sq⟩ :=
    child_gauge_scalars_aux_ladder Cg T k hk hS hB hlog
  have hρpos : 0 < T.rho k := by linarith
  have hw := hcf.window
  rw [min_eq_right hms, htk, hσ1] at hw
  have he := hcf.elapsed.2 hms
  rw [hσk] at he
  have h316 : 316 ≤ T.sigmaFlat (k - 1) := by
    refine le_trans ?_ hσlo
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hρh : (T.rho k ^ (1 / 2 : ℝ)) ^ 2 = T.rho k := by cas
  have hρhpos : 0 < T.rho k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
  have hσk_eq : T.sigmaFlat k = T.sigmaFlat (k - 1) * T.rho k ^ (1 / 2 : ℝ) := by
    have h1 : T.sigmaFlat k ^ 2 = (T.sigmaFlat (k - 1) * T.rho k ^ (1 / 2 : ℝ)) ^ 2 := by grind
    exact (pow_left_inj₀ (Real.sqrt_nonneg _) (mul_nonneg hσpos.le hρhpos.le) (by norm_num)).1 h1
  have hone : 1 ≤ 3.3 * T.rho k ^ (1 / 2 : ℝ) * T'.psi0 (k + 1) := by
    calc (1 : ℝ) = (T'.psi0 (k + 1))⁻¹ * T'.psi0 (k + 1) := by field_simp
      _ ≤ 3.3 * T.rho k ^ (1 / 2 : ℝ) * T'.psi0 (k + 1) := mul_le_mul_of_nonneg_right hψinv hψpos.le
  have hprod : T.sigmaFlat (k - 1) ≤ 3.3 * (T'.psi0 (k + 1) * T.sigmaFlat k) := by
    rw [hσk_eq]
    have := mul_le_mul_of_nonneg_left hone hσpos.le
    nlinarith
  have h95 : 95 ≤ T'.psi0 (k + 1) * T.sigmaFlat k := by linarith
  have hdt : 0 ≤ t - T'.manStart (k + 1) := by linarith
  have h2 : (t - T'.manStart (k + 1)) * 95 ≤ 3.8 := (mul_le_mul_of_nonneg_left h95 hdt).trans he
  have h3 : T'.manStart (k + 1) - T.t k ≤ 1.09 / 316 :=
    hw.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) h316)
  nlinarith

/-- The child's gauge scalars clear the thresholds of chapter 07: its frequency satisfies the
frequency gauge relations to the parent, `N k^2 ≤ N (k + 1)`, and is above `NStar βnext`. -/
theorem child_gauge_scalars {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (cstar : ControlMember flatScheme)
    (hgain : 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ)
    (hboot : (∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s) ∧
      (StagePDE Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageSizes Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageJets Cε (run cstar) k ((run cstar).t (k + 1)) ∧
        Abs10UpTo (k + 1) ((run cstar).epsJ Cε) (fun j ↦ (run cstar).psi0 j) ∧
        TowerEstimates.TowerData.ClassFacts (run cstar) k ((run cstar).t (k + 1)) ∧
        ∀ m, 1 ≤ m → m ≤ k → (run cstar).IntervalL m ((run cstar).tIn m) ((run cstar).t (k + 1)))) :
    3 ≤ Real.log ((run cstar).N (k + 1)) ∧
    (0 < (run cstar).psi0 (k + 1) ∧ (run cstar).psi0 (k + 1) ≤ 1 / 100) ∧
    2500 / (run cstar).psi0 (k + 1) ^ 2 ≤ ((run cstar).P (k + 1)).gauge (Cg βnext) ∧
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
    NStar βnext ≤ (run cstar).N (k + 1) := by
  set T' := run cstar
  have hr := hrun cstar
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κ := hD.kpos
  have hS : T.State Cg k := hD.state
  have hBT : T.BaseOK := hD.base
  have hR := hS.1
  have hag := hr.agrees
  have htk : T'.t k = T.t k := (hag.times k le_rfl).1
  have hPk : T'.P k = T.P k := (hag.params k le_rfl).1
  have hk0 : k ≠ 0 := by omega
  have hNk' : T'.N k = T.N k := by simp [TowerData.N, hk0, hPk]
  have hβ : (T'.P (k + 1)).β = βnext := hr.beta
  set p := T'.P (k + 1) with hp
  have hβpos : 0 < βnext := hβ ▸ p.β_pos
  have hβle : βnext ≤ 1 / 80 := hβ ▸ p.β_le
  have hNk1 : T'.N (k + 1) = p.N := by rw [hp]; simp [TowerData.N]
  have hψdef : T'.psi0 (k + 1) = p.psi0 := rfl
  have ht0 : 0 ≤ T.t k := by
    have := hR.t_mono.monotoneOn (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (Nat.zero_le k)
    rw [hR.t_zero] at this; exact this
  obtain ⟨htms, hmst⟩ := hr.tD_gt
  have htk1 : T.t k ≤ T'.t (k + 1) := (htms.trans hmst).le
  have htIn : T'.tIn (k + 1) = T.t k := by unfold TowerData.tIn; rw [Nat.add_sub_cancel, htk]
  obtain ⟨_, _, _, hρ10, _, _, hA2, _, hσstep, hσ1pos, _, _⟩ :=
    child_gauge_scalars_aux_ladder Cg T k hk hS hBT hD.klog
  obtain ⟨hNkpos, _, _, _, hNβA, hψkpos, hψkle, _⟩ :=
    child_gauge_scalars_aux_parked Cg T k hk hS hBT
  have hβk : 0 < (T.P k).β := (T.P k).β_pos
  have hβkle : (T.P k).β ≤ 1 / 80 := (T.P k).β_le
  have hCgk : 0 ≤ Cg (T.P k).β := le_trans (by positivity) (hD.cg _ hβk hβkle)
  obtain ⟨-, habsEk⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg (T.P k).β (T.N k) hβk hCgk
    ((hD.ndom _ hβk).trans (hD.thr k hk le_rfl))
  obtain ⟨hκAk, h6400k, hNke, hσkN, -⟩ := child_gauge_scalars_aux_layerk Cg T k hk hS hBT habsEk
  obtain ⟨hθpos, hψSle, hfkpos, hθratio, hψSdef⟩ :=
    child_gauge_scalars_aux_steer Cg T k hk hS hBT hD.klog
  have hρpos : 0 < T.rho k := by linarith only [hρ10]
  have hρhnn : 0 ≤ T.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρpos.le _
  have hΛ : 0 ≤ p.Λ := le_trans (mul_nonneg (by norm_num) hρhnn) hgain
  obtain ⟨_, h8, hpNpos⟩ := child_gauge_scalars_aux_logN p hΛ
  have hN1pos : 0 < T'.N (k + 1) := by rw [hNk1]; exact hpNpos
  set L := Real.log (T'.N (k + 1)) with hL
  have hLp : Real.log p.N = L := by rw [hL, hNk1]
  rw [hLp, hβ] at h8
  have hL507 : 5.07 * βnext * T.rho k ^ (1 / 2 : ℝ) ≤ L := by
    have hg8 : 8 * βnext * (0.634 * T.rho k ^ (1 / 2 : ℝ)) ≤ 8 * βnext * p.Λ :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    have : 0 ≤ βnext * T.rho k ^ (1 / 2 : ℝ) := mul_nonneg hβpos.le hρhnn
    linarith only [h8, hg8, this]
  have h12 : NStar βnext ≤ T'.N (k + 1) := by
    have hb := hD.esc.b
    by_cases hpos : 0 < NStar βnext
    · rw [← Real.exp_log hpos, ← Real.exp_log hN1pos]; exact Real.exp_le_exp.2 (hb.trans hL507)
    · linarith
  have hCg : 8 / βnext + 4 ≤ Cg βnext := hD.cg βnext hβpos hβle
  have hCg0 : 0 ≤ Cg βnext := le_trans (by positivity) hCg
  obtain ⟨-, habsE⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg Kexp) Cg βnext (T'.N (k + 1)) hβpos hCg0
    ((hD.ndom βnext hβpos).trans h12)
  obtain ⟨h6400, hβinv, h16, he30, _, hL1⟩ :=
    child_gauge_scalars_aux_abs14 βnext L hβpos hβle habsE.abs14
  have hLpos : 0 < L := by linarith only [h6400]
  have hg : p.gauge (Cg βnext) = L ^ (Cg βnext) := by unfold LayerParams.gauge; rw [hLp]
  have h644 : (644 : ℝ) ≤ 8 / βnext + 4 := by
    have : (80 : ℝ) ≤ 1 / βnext := by rw [le_div_iff₀ hβpos]; linarith only [hβle, hβpos]
    have h8' : 8 / βnext = 8 * (1 / βnext) := by ring
    linarith only [this, h8']
  have hdom : ∀ X a : ℝ, a ≤ 644 → X ≤ L ^ a → X ≤ p.gauge (Cg βnext) := fun X a ha hX ↦ by
    rw [hg]; exact child_gauge_scalars_aux_mono L a _ X hL1 (ha.trans (h644.trans hCg)) hX
  have hgpos : 0 < p.gauge (Cg βnext) := by rw [hg]; exact Real.rpow_pos_of_pos hLpos _
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = L * (1 / βnext) / 5.07 := ⟨_, rfl⟩
  have hW1 : T.rho k ^ (1 / 2 : ℝ) ≤ W := by
    have h1 : T.rho k ^ (1 / 2 : ℝ) * (5.07 * βnext) ≤ L := by linarith only [hL507]
    rw [hW, le_div_iff₀ (by norm_num), show L * (1 / βnext) = L / βnext by ring, le_div_iff₀ hβpos];
        linarith only [h1]
  have hWL : W ≤ L ^ 2 / 405 := by
    rw [hW]
    have h3 : L * (1 / βnext) / 5.07 ≤ L * (L / 80) / 5.07 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hβinv hLpos.le) (by norm_num)
    have h4 : L * (L / 80) / 5.07 = L ^ 2 / 405.6 := by ring
    have h5 : L ^ 2 / 405.6 ≤ L ^ 2 / 405 :=
      div_le_div_of_nonneg_left (sq_nonneg L) (by norm_num) (by norm_num)
    linarith only [h3, h4, h5]
  have hsqrtρ : T.rho k ^ (1 / 2 : ℝ) ≤ L ^ 2 / 405 := hW1.trans hWL
  have hρh2 : (T.rho k ^ (1 / 2 : ℝ)) ^ 2 = T.rho k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρpos.le]; norm_num
  have hWnn : 0 ≤ W := hρhnn.trans hW1
  have hρW : T.rho k ≤ W ^ 2 := by rw [← hρh2]; exact pow_le_pow_left₀ hρhnn hW1 2
  have hρL : T.rho k ≤ (L ^ 2 / 405) ^ 2 := by rw [← hρh2]; exact pow_le_pow_left₀ hρhnn hsqrtρ 2
  have hpr : IsPartialRun T T' k cstar βnext (T'.t (k + 1)) :=
    isPartialRun_of_isStageRun T T' k cstar βnext hr ht0 _ ⟨htk1, le_rfl⟩
  have hrecs := hboot.1
  have hpde : ∀ s ∈ Icc (T.t k) (T'.t (k + 1)), StagePDE Cg T' k s := fun s hs ↦ (hrecs s hs).2.2.1
  obtain ⟨_, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD cstar T' _ hpr (T'.t (k + 1))
    ⟨htms.trans hmst, le_rfl⟩ hpde
  have hcf := hboot.2.2.2.2.2.1
  have hrec3 : ∀ s ∈ Icc (T.t k) (T'.t (k + 1)), StageCond T T' k s ∧ StagePDE Cg T' k s ∧
      StageJets Cε T' k s :=
    fun s hs ↦ ⟨(hrecs s hs).1, (hrecs s hs).2.2.1, (hrecs s hs).2.2.2.2⟩
  obtain ⟨-, hA4win, hwinlo, hwinhi, hAkpos'⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD cstar T'
    (T'.t (k + 1)) hpr (T'.t (k + 1)) ⟨htk1, le_rfl⟩ hrec3 (T'.manStart (k + 1))
    ⟨htms.le, le_min hmst.le le_rfl⟩
  obtain ⟨-, -, -, -, -, -, -, hlay, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext cstar T' hr
    (fun s hs ↦ hrecs s ⟨hs.1, hs.2.trans hmst.le⟩) hboot.2.2.2.2.1
  have hAfk' : T'.Aflat k = T.Aflat k := (hlay k le_rfl).2.1
  have hAfk1' : T'.Aflat (k - 1) = T.Aflat (k - 1) := (hlay (k - 1) (by omega)).2.1
  have hσk' : T'.sigmaFlat k = T.sigmaFlat k := by unfold TowerData.sigmaFlat; rw [hAfk']
  have hσ1' : T'.sigmaFlat (k - 1) = T.sigmaFlat (k - 1) := by
    unfold TowerData.sigmaFlat; rw [hAfk1']
  obtain ⟨hψpos, hψ100, hψinv0⟩ :=
    child_gauge_scalars_aux_psi0 T T' k hκ hr.sched.1 (by rw [hr.sched.2]; rfl)
    hAfk' ⟨hwinlo, hwinhi⟩ hθpos hψSle hfkpos hψSdef
  have he041 : Real.exp 0.041 ≤ 1.043 := by cega
  have hψinv : (T'.psi0 (k + 1))⁻¹ ≤ 3.3 * T.rho k ^ (1 / 2 : ℝ) := by
    have :=
      mul_le_mul he041 hθratio (mul_nonneg (inv_pos.2 hθpos).le (Real.rpow_nonneg hfkpos.le _))
          (by norm_num)
    linarith only [this, hψinv0, hρhnn]
  have hψL : (T'.psi0 (k + 1))⁻¹ ≤ L ^ 2 / 100 := by linarith
  have hψinvpos : 0 < (T'.psi0 (k + 1))⁻¹ := inv_pos.2 hψpos
  have hβkge : βnext ≤ (T.P k).β := by
    rcases hD.beta with h | h <;> rw [h]; linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = L / (2 * βnext) := ⟨_, rfl⟩
  have hWY : W ≤ Y := by
    rw [hW, hY, show L * (1 / βnext) / 5.07 = L / (5.07 * βnext) by field_simp]
    exact div_le_div_of_nonneg_left hLpos.le (by positivity) (by linarith)
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ W := by
      rw [hW, le_div_iff₀ (by norm_num)]
      have h80 : (80 : ℝ) ≤ 1 / βnext := by rw [le_div_iff₀ hβpos]; linarith
      have := mul_le_mul h6400 h80 (by norm_num) hLpos.le
      linarith only [this]
    linarith only [this, hWY]
  have hYL2 : Y ≤ L ^ 2 := by
    rw [hY, div_le_iff₀ (by positivity)]
    have h1 : L * (1 / βnext) ≤ L * (L / 80) := mul_le_mul_of_nonneg_left hβinv hLpos.le
    have h2 : L = L * (1 / βnext) * βnext := by field_simp
    calc L = L * (1 / βnext) * βnext := h2
      _ ≤ L * (L / 80) * βnext := mul_le_mul_of_nonneg_right h1 hβpos.le
      _ = L ^ 2 * (2 * βnext) * (1 / 160) := by ring
      _ ≤ L ^ 2 * (2 * βnext) := mul_le_of_le_one_right (by positivity) (by norm_num)
  have hNβY : T.N k ^ (T.P k).β ≤ Y ^ 4 := by
    calc T.N k ^ (T.P k).β ≤ T.Aflat k := hNβA
      _ ≤ T.rho k ^ 2 := hA2
      _ ≤ (W ^ 2) ^ 2 := pow_le_pow_left₀ hρpos.le hρW 2
      _ = W ^ 4 := by ring
      _ ≤ Y ^ 4 := pow_le_pow_left₀ hWnn hWY 4
  have h11ii : T.N k ≤ Y ^ (4 / (T.P k).β) := by
    have h1 : (T.N k ^ (T.P k).β) ^ (1 / (T.P k).β) ≤ (Y ^ 4) ^ (1 / (T.P k).β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hNkpos.le _) hNβY (by positivity)
    rw [← Real.rpow_mul hNkpos.le, mul_one_div_cancel hβk.ne', Real.rpow_one] at h1
    rw [show (Y ^ 4 : ℝ) = Y ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (by linarith)] at h1
    rwa [show (4 : ℝ) * (1 / (T.P k).β) = 4 / (T.P k).β by ring] at h1
  have hYpos : 0 < Y := by linarith only [hY1]
  have hlnNk : Real.log (T.N k) ≤ 8 / βnext * Real.log L := by
    have h1 : (T.P k).β * Real.log (T.N k) ≤ 4 * Real.log Y := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hNkpos _) hNβY
      rw [Real.log_rpow hNkpos, Real.log_pow] at this; push_cast at this; linarith only [this]
    have h2 : Real.log Y ≤ 2 * Real.log L := by
      have := Real.log_le_log hYpos hYL2
      rw [Real.log_pow] at this; push_cast at this; linarith only [this]
    have h3 : (T.P k).β * Real.log (T.N k) ≤ 8 * Real.log L := by linarith only [h1, h2]
    rw [div_mul_eq_mul_div, le_div_iff₀ hβpos]
    have hlogpos : 0 ≤ Real.log (T.N k) := by linarith only [h6400k]
    have := mul_le_mul_of_nonneg_left hβkge hlogpos
    linarith only [this, h3]
  have hlogLnn : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h11iv : T.N k ^ 2 ≤ T'.N (k + 1) := by
    have h1 : 2 * Real.log (T.N k) ≤ L := by
      have : 8 / βnext * Real.log L * 2 ≤ L := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hβpos]; linarith only [h16]
      linarith only [this, hlnNk]
    rw [← Real.exp_log (pow_pos hNkpos 2), ← Real.exp_log hN1pos, Real.log_pow, ← hL]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hNkg : T.N k ≤ p.gauge (Cg βnext) := by
    rw [hg, ← Real.exp_log hNkpos, Real.rpow_def_of_pos hLpos]
    refine Real.exp_le_exp.2 ?_
    calc Real.log (T.N k) ≤ 8 / βnext * Real.log L := hlnNk
      _ = Real.log L * (8 / βnext) := by ring
      _ ≤ Real.log L * Cg βnext := mul_le_mul_of_nonneg_left (by linarith) hlogLnn
  have hAf4eq : (T'.bg (k + 1) (T'.t (k + 1))).Aflat = T'.Aflat4 (k + 1) := by
    simp only [TowerData.Aflat4, TowerData.Glt, Background.Aflat, Background.G,
        TowerData.bg, min_self,
      min_eq_left (show T'.tIn (k + 1) ≤ T'.t (k + 1) by rw [htIn]; exact htk1)]
  have hA4le : T'.Aflat4 (k + 1) ≤ (1 + 3.8e-9) * T.Aflat k := by grind
  have hA4pos : 0 < T'.Aflat4 (k + 1) := by
    have hlo := (abs_le.mp hA4win).1
    linarith only [hlo, hAkpos']
  have hσbg : (T'.bg (k + 1) (T'.t (k + 1))).sigma κ = Real.sqrt (κ * T'.Aflat4 (k + 1)) := by
    unfold Background.sigma; rw [hAf4eq]
  have hκA4 : κ * T'.Aflat4 (k + 1) ≤ 4 * T.N k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA4le hκ.le
    linarith only [this, hκAk, sq_nonneg (T.N k)]
  have hσle : Real.sqrt (κ * T'.Aflat4 (k + 1)) ≤ 2 * T.N k := by
    calc Real.sqrt (κ * T'.Aflat4 (k + 1)) ≤ Real.sqrt (4 * T.N k ^ 2) := Real.sqrt_le_sqrt hκA4
      _ = 2 * T.N k := by
          rw [show (4 : ℝ) * T.N k ^ 2 = (2 * T.N k) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hσbgpos : 0 < Real.sqrt (κ * T'.Aflat4 (k + 1)) := Real.sqrt_pos.2 (mul_pos hκ hA4pos)
  have h10a : (T'.N k)⁻¹ ≤ 2 / (T'.bg (k + 1) (T'.t (k + 1))).sigma κ := by
    rw [hσbg, hNk', inv_eq_one_div, div_le_div_iff₀ hNkpos hσbgpos]; linarith
  have h10b : T.t k + (T'.N k)⁻¹ ≤ T'.manStart (k + 1) := by
    have hdrv := (hrecs (T'.t (k + 1)) ⟨htk1, le_rfl⟩).2.1
    have h6 := hdrv.2.2.2.2.2.1 hk hmst.le
    have hN : (T'.N k)⁻¹ ≤ 0.7 / T.sigmaFlat (k - 1) := by
      rw [hNk', inv_eq_one_div, div_le_div_iff₀ hNkpos hσ1pos]
      linarith only [hσstep, hσkN, hσ1pos.le]
    linarith only [hN, h6]
  have hera : T'.t (k + 1) - T.t k ≤ 1 :=
    child_gauge_scalars_aux_era Cg T T' k hk hS hBT hD.klog (T'.t (k + 1)) hcf hmst.le htk hσ1'
      hσk' hψpos hψinv
  obtain ⟨hκe, hκie⟩ := child_gauge_scalars_aux_kappa hκ hD.klog
  refine ⟨by linarith only [h6400], ⟨hψpos, hψ100⟩, ?_,
      ⟨hdom κ 4 (by norm_num) (hκe.trans he30), ?_⟩, ?_, ⟨?_, ?_⟩, ?_,
      by linarith only [hera, h6400],
    ⟨?_, ?_⟩, ⟨h10a, h10b⟩, ⟨?_, ?_, ?_⟩, h12⟩
  · apply hdom _ 4 (by norm_num)
    have h1 : 2500 / T'.psi0 (k + 1) ^ 2 = 2500 * ((T'.psi0 (k + 1))⁻¹) ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
    rw [h1, show L ^ (4 : ℝ) = (L ^ 2) ^ 2 by norm_cast; ring]
    have h2 : ((T'.psi0 (k + 1))⁻¹) ^ 2 ≤ (L ^ 2 / 100) ^ 2 := pow_le_pow_left₀ hψinvpos.le hψL 2
    linarith [sq_nonneg (L ^ 2)]
  · have : κ⁻¹ ≤ p.gauge (Cg βnext) := hdom _ 4 (by norm_num) (hκie.trans he30)
    rw [inv_le_comm₀ hgpos hκ]; exact this
  · rw [hAf4eq]
    apply hdom _ 9 (by norm_num)
    have hR2 := pow_le_pow_left₀ hρpos.le hρL 2
    have hA : T'.Aflat4 (k + 1) ≤ 2 * ((L ^ 2 / 405) ^ 2) ^ 2 := by linarith [hA2, hA4le]
    have hL9 : 2 * ((L ^ 2 / 405) ^ 2) ^ 2 ≤ L ^ (9 : ℝ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h8 : 0 ≤ L ^ 8 := by positivity
      rw [show 2 * ((L ^ 2 / 405) ^ 2) ^ 2 = L ^ 8 * (2 / 405 ^ 4) by ring,
          show L ^ 9 = L ^ 8 * L by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [h6400]) h8
    exact hA.trans hL9
  · rw [hNk']; linarith only [hNke, Real.add_one_le_exp (1 : ℝ)]
  · rw [hNk']; exact hNkg
  · change 10 / p.psi0 ≤ L ^ (8 / βnext + 4)
    rw [← hψdef]
    have h1 : 10 / T'.psi0 (k + 1) ≤ L ^ (2 : ℝ) := by
      rw [div_eq_mul_inv, show L ^ (2 : ℝ) = L ^ 2 by norm_cast]; linarith only [hψL, sq_nonneg L]
    exact child_gauge_scalars_aux_mono L 2 _ _ hL1 (by linarith only [h644]) h1
  · change 0 < 10 / p.psi0 * p.ell
    rw [← hψdef]; unfold LayerParams.ell
    exact mul_pos (div_pos (by norm_num) hψpos) (Real.rpow_pos_of_pos hpNpos _)
  · change 10 / p.psi0 * p.ell ≤ 1
    rw [← hψdef]; unfold LayerParams.ell
    have hNexp : p.N = Real.exp L := by rw [← hLp, Real.exp_log hpNpos]
    rw [hNexp, ← Real.exp_mul, hβ]
    have h1 : 10 / T'.psi0 (k + 1) ≤ Real.exp (2 * (βnext * L)) := by
      have h2 : 10 / T'.psi0 (k + 1) ≤ L ^ 2 := by
        rw [div_eq_mul_inv]; linarith only [hψL, sq_nonneg L]
      refine h2.trans ?_
      rw [← Real.exp_log (pow_pos hLpos 2), Real.log_pow]; exact Real.exp_le_exp.2
          (by push_cast; linarith)
    have h3 : Real.exp (2 * (βnext * L)) * Real.exp (L * -(2 * βnext)) = 1 := by cas
    calc 10 / T'.psi0 (k + 1) * Real.exp (L * -(2 * βnext))
        ≤ Real.exp (2 * (βnext * L)) * Real.exp (L * -(2 * βnext)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := h3
  · rw [hNk']; exact hNke
  · rw [hNk', hPk, ← hY]; exact h11ii
  · rw [hNk']; exact h11iv

/-- The shear rates of the layers of `T'` are continuous on stage `k`, from the continuity of the
amplitude propagators and the smoothness of the steering angle. -/
theorem Omega_continuousOn_of_run {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ) (t₁ : ℝ)
    (ht0 : 0 ≤ T.t k) (htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k) (hkt₁ : T.t k ≤ t₁)
    (hsmooth : ContDiffOn ℝ ∞ T'.ψ (Icc 0 t₁))
    (hRc : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁)) :
    ∀ m, m ≤ k → ContinuousOn (T'.Omega m) (Icc (T.t k) t₁) := by
  have hsub : Icc (T.t k) t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have hW : ∀ m, 1 ≤ m → m ≤ k + 1 → ContinuousOn (T'.whatD m) (Icc (T.t k) t₁) := by
    intro m hm1 hm
    have hRc := hRc m hm1 hm
    have htin' : T'.tIn m ≤ T.t k := htin m (by omega)
    have hmaps : MapsTo (fun t : ℝ ↦ (t, T'.tIn m)) (Icc (T.t k) t₁)
        (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) :=
      fun t ht ↦ ⟨⟨htin'.trans ht.1, ht.2⟩, ⟨le_rfl, htin'.trans (ht.1.trans ht.2)⟩⟩
    have hsl : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m)) (Icc (T.t k) t₁) :=
      hRc.comp (continuousOn_id.prodMk continuousOn_const) hmaps
    have hv : ContinuousOn (fun t ↦ T'.Rhat m t (T'.tIn m) (e 0)) (Icc (T.t k) t₁) :=
      (ContinuousLinearMap.apply ℝ R2 (e 0)).continuous.comp_continuousOn hsl
    exact (continuous_apply 1).comp_continuousOn ((PiLp.continuous_ofLp 2 _).comp_continuousOn hv)
  have hramp : ∀ m, ContinuousOn (T'.ramp m) (Icc (T.t k) t₁) := fun m ↦
    (Pr.hw.smooth.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hOm0 : ContinuousOn T'.Om0 (Icc (T.t k) t₁) := by
    have hfun : T'.Om0 = fun t' ↦ κ * T'.base.A0 * ∫ τ in (0 : ℝ)..t', Real.sin (T'.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.ψ τ)) (uIcc 0 t₁) volume := by
      rw [uIcc_of_le (ht0.trans hkt₁)]
      exact (Real.continuous_sin.comp_continuousOn hsmooth.continuousOn).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (ht0.trans hkt₁)] at hprim
    exact (continuousOn_const.mul hprim).mono hsub
  intro m hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; have : T'.Omega 0 = T'.Om0 := by funext s; simp [TowerData.Omega]
    rw [this]; exact hOm0
  · have heq : T'.Omega m = fun s ↦
        TowerData.sgnAmp * (T'.nu m * (T'.ramp m s * (T'.P m).thetaSeed * T'.whatD m s)) := by
      funext s; simp [TowerData.Omega, Nat.pos_iff_ne_zero.1 hpos]
    rw [heq]
    exact continuousOn_const.mul
        (continuousOn_const.mul ((((hramp m).mul continuousOn_const)).mul (hW m hpos (by omega))))

/-- The vorticities of the older layers are continuous on the stage. -/
private theorem stage_strain_bound_aux_older_aux_cont {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (βnext : ℝ)
    (c : ControlMember flatScheme) (T' : TowerData κ Pr) (t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁)
    (ht0 : 0 ≤ T.t k) (htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k) :
    ∀ m, m ≤ k → ContinuousOn (T'.Omega m) (Icc (T.t k) t₁) := by
  obtain ⟨_, -, -, hkt₁, -, -, -, -, -, hsmooth, -, hkc, -, -⟩ := id hrun
  exact Omega_continuousOn_of_run T T' k t₁ ht0 htin hkt₁ hsmooth fun m hm1 hm ↦ (hkc m hm1 hm).2.1

/-- The strain from the older layers on the stage is at most `2.3`, and at most `2.04` before the
manoeuvre. -/
private theorem stage_strain_bound_aux_older {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hwin : min ts (T'.manStart (k + 1)) - T.t k ≤ 0.96 / T.sigmaFlat (k - 1))
    (hsweep : ∫ t' in (T.t k)..(min ts (T'.manStart (k + 1))), |T'.Omega (k - 1) t'| ≤ 2.03) :
    T'.strain k (T.t k) ts ≤ 2.3 ∧ (ts ≤ T'.manStart (k + 1) → T'.strain k (T.t k) ts ≤ 2.04) := by
  obtain ⟨_, hk, _, ht0D, htks, htst, _, _, _, hlay, hsum, -, -, -, hσpos, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ by
    change T'.t (m - 1) ≤ T.t k; rw [(hlay (m - 1) (by omega)).2.2.1]; exact hti (m - 1) k
        (by omega) le_rfl
  have hcont := stage_strain_bound_aux_older_aux_cont T k βnext c T' t₁ hrun ht0 htin
  have hΩ : ∀ u ∈ Icc (T.t k) ts, ∀ i, i < k → |T'.Omega i u| ≤ 2.63 * T'.sigmaFlat i := fun u hu ↦
    (chain_drive_man_budget_aux_windows NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec u hu).1
  set σ : ℝ := T'.sigmaFlat (k - 1) with hσdef
  set m : ℝ := min ts (T'.manStart (k + 1))
  have hkm : T.t k ≤ m := le_min htks ht0D.le
  have hmts : m ≤ ts := min_le_left _ _
  have hdeep : ∀ u ∈ Icc (T.t k) ts, (∑ i ∈ Finset.range (k - 1), |T'.Omega i u|) ≤
      2.63 * (1.1e-5 * σ) := by
    intro u hu
    calc (∑ i ∈ Finset.range (k - 1), |T'.Omega i u|) ≤ ∑ i ∈ Finset.range (k - 1),
          2.63 * T'.sigmaFlat i :=
          Finset.sum_le_sum fun i hi ↦ hΩ u hu i (by have := Finset.mem_range.1 hi; omega)
      _ = 2.63 * ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i := by rw [Finset.mul_sum]
      _ ≤ 2.63 * (1.1e-5 * σ) := mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hsplit : ∀ u, (∑ i ∈ Finset.range k, |T'.Omega i u|) =
      |T'.Omega (k - 1) u| + ∑ i ∈ Finset.range (k - 1), |T'.Omega i u| := by
    intro u
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Finset.sum_range_succ, Nat.add_sub_cancel, add_comm]
  have hall : ∀ u ∈ Icc (T.t k) ts, (∑ i ∈ Finset.range k, |T'.Omega i u|) ≤
      2.63 * (1 + 1.1e-5) * σ := by
    intro u hu
    rw [hsplit u]
    have h1 := hΩ u hu (k - 1) (by omega)
    have h2 := hdeep u hu
    linarith
  have hcI : ∀ i, i < k → ContinuousOn (fun τ ↦ |T'.Omega i τ|) (Icc (T.t k) ts) := fun i hi ↦
    continuous_abs.comp_continuousOn ((hcont i hi.le).mono (Icc_subset_Icc le_rfl htst))
  have hFc : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range k, |T'.Omega i τ|) (Icc (T.t k) ts) :=
    continuousOn_finsetSum (Finset.range k) (fun i hi ↦ hcI i (Finset.mem_range.mp hi))
  have hGc : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range (k - 1), |T'.Omega i τ|) (Icc (T.t k) ts) :=
    continuousOn_finsetSum (Finset.range (k - 1)) (fun i hi ↦
      hcI i (by have := Finset.mem_range.mp hi; omega))
  have hPc : ContinuousOn (fun τ ↦ |T'.Omega (k - 1) τ|) (Icc (T.t k) ts) := hcI (k - 1) (by omega)
  have hF1 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.Omega i τ|) volume (T.t k) m :=
    (hFc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hF2 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.Omega i τ|) volume m ts :=
    (hFc.mono (Icc_subset_Icc hkm le_rfl)).intervalIntegrable_of_Icc hmts
  have hG1 : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range (k - 1), |T'.Omega i τ|)
      volume (T.t k) m :=
    (hGc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hP1 : IntervalIntegrable (fun τ ↦ |T'.Omega (k - 1) τ|) volume (T.t k) m :=
    (hPc.mono (Icc_subset_Icc le_rfl hmts)).intervalIntegrable_of_Icc hkm
  have hwin' : m - T.t k ≤ 0.96 / σ := by rw [hσdef, (hlay (k - 1) (by omega)).2.2.2.1]; exact hwin
  have hwinσ : (m - T.t k) * σ ≤ 0.96 := by
    have := mul_le_mul_of_nonneg_right hwin' hσpos.le
    rwa [div_mul_cancel₀ _ hσpos.ne'] at this
  have hI1 : (∫ τ in (T.t k)..m, ∑ i ∈ Finset.range k, |T'.Omega i τ|) ≤
      2.03 + 2.63 * 1.1e-5 * 0.96 := by
    have heq : (∫ τ in (T.t k)..m, ∑ i ∈ Finset.range k, |T'.Omega i τ|) =
        (∫ τ in (T.t k)..m, |T'.Omega (k - 1) τ|) + ∫ τ in (T.t k)..m, ∑ i ∈ Finset.range (k - 1),
          |T'.Omega i τ| := by
      cas
    rw [heq]
    have hG : (∫ τ in (T.t k)..m, ∑ i ∈ Finset.range (k - 1), |T'.Omega i τ|) ≤
        2.63 * 1.1e-5 * 0.96 := by
      calc (∫ τ in (T.t k)..m, ∑ i ∈ Finset.range (k - 1), |T'.Omega i τ|) ≤ ∫ _ in (T.t k)..m,
            2.63 * (1.1e-5 * σ) :=
            intervalIntegral.integral_mono_on hkm hG1 intervalIntegrable_const
              (fun u hu ↦ hdeep u ⟨hu.1, hu.2.trans hmts⟩)
        _ = (m - T.t k) * (2.63 * (1.1e-5 * σ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = 2.63 * 1.1e-5 * ((m - T.t k) * σ) := by ring
        _ ≤ 2.63 * 1.1e-5 * 0.96 := mul_le_mul_of_nonneg_left hwinσ (by norm_num)
    linarith [hsweep]
  have hσdur : σ * (ts - m) ≤ 0.076 := by
    rcases le_or_gt ts (T'.manStart (k + 1)) with hle | hlt
    · have : m = ts := min_eq_left hle
      rw [this, sub_self, mul_zero]; norm_num
    · have hms := hlt.le
      have hm' : m = T'.manStart (k + 1) := min_eq_right hms
      have hel := helapsed hms
      have hρ :=
        (chain_drive_man_budget_aux_rho NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
            hrun ts hts hrec hms).2
      have hd0 : 0 ≤ ts - T'.manStart (k + 1) := by linarith
      rw [hm']
      calc σ * (ts - T'.manStart (k + 1)) ≤ 0.02 * (T'.sigmaFlat k * T'.psi0 (k + 1)) *
            (ts - T'.manStart (k + 1)) :=
            mul_le_mul_of_nonneg_right hρ hd0
        _ = 0.02 * ((ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k)) := by ring
        _ ≤ 0.02 * 3.8 := mul_le_mul_of_nonneg_left hel (by norm_num)
        _ = 0.076 := by norm_num
  have hI2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) ≤
      2.63 * (1 + 1.1e-5) * (σ * (ts - m)) := by
    calc (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) ≤ ∫ _ in m..ts,
          2.63 * (1 + 1.1e-5) * σ :=
          intervalIntegral.integral_mono_on hmts hF2 intervalIntegrable_const (fun u hu ↦
            hall u ⟨hkm.trans hu.1, hu.2⟩)
      _ = (ts - m) * (2.63 * (1 + 1.1e-5) * σ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = 2.63 * (1 + 1.1e-5) * (σ * (ts - m)) := by ring
  have htot : T'.strain k (T.t k) ts = (∫ τ in (T.t k)..m, ∑ i ∈ Finset.range k, |T'.Omega i τ|) +
      ∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ| := by
    change (∫ τ in (T.t k)..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) = _
    rw [intervalIntegral.integral_add_adjacent_intervals hF1 hF2]
  refine ⟨?_, fun hle ↦ ?_⟩
  · have h2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) ≤ 2.63 * (1 + 1.1e-5) * 0.076 :=
      hI2.trans (mul_le_mul_of_nonneg_left hσdur (by norm_num))
    have : (2.03 + 2.63 * 1.1e-5 * 0.96) + 2.63 * (1 + 1.1e-5) * 0.076 ≤ (2.3 : ℝ) := by norm_num
    linarith
  · have hm0 : m = ts := min_eq_left hle
    have h2 : (∫ τ in m..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) ≤ 0 := by cas
    have : (2.03 + 2.63 * 1.1e-5 * 0.96) ≤ (2.04 : ℝ) := by norm_num
    linarith

/-- The parent's vorticity integrated over the stage is at most `5.6 / psi0 (k + 1)`. -/
private theorem stage_strain_bound_aux_lever {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hW3 : T'.psi0 (k + 1) * ‖T'.xiN (k + 1) ts‖ ≤ 4.2)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s)
    (hbud : T'.manStart (k + 1) ≤ ts → ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) ts)
    (hτ : ∀ u ∈ Icc (T.t k) ts, |T'.tauTilt k u| < Real.pi / 2)
    (hkhat : ∀ u ∈ Icc (T'.manStart (k + 1)) ts, 0.991 ≤ T'.khat k u)
    (hcf : TowerEstimates.TowerData.ClassFacts T' k ts)
    (hwin0 : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), T'.Omega k u = 0) :
    ∫ τ in (T.t k)..ts, |T'.Omega k τ| ≤ 5.6 / T'.psi0 (k + 1) := by
  have hk : 1 ≤ k := hD.hk
  have hk0 : k ≠ 0 := by omega
  have hκ : 0 < κ := hD.kpos
  have hS := hD.state
  have hSR := hS.1
  obtain ⟨htks, htst⟩ := hts
  set ms := T'.manStart (k + 1)
  obtain ⟨hθpos, -, _, -, -⟩ := child_gauge_scalars_aux_steer Cg T k hk hS hD.base hD.klog
  have hψ0 : 0 < T'.psi0 (k + 1) := by
    change 0 < ((T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)))
    rw [hrun.2.2.1]
    exact mul_pos hθpos (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  have hgoalpos : 0 < 5.6 / T'.psi0 (k + 1) := div_pos (by norm_num) hψ0
  rcases eq_or_lt_of_le htks with heq | htk
  · rw [← heq, intervalIntegral.integral_same]; exact hgoalpos.le
  have hrec3 : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧
      StageJets Cε T' k s :=
    fun s hs ↦ ⟨(hrec s hs).1, (hrec s hs).2.2.1, (hrec s hs).2.2.2.2⟩
  have hpde : ∀ s ∈ Icc (T.t k) ts, StagePDE Cg T' k s := fun s hs ↦ (hrec s hs).2.2.1
  have helapsed := hcf.elapsed.2
  obtain ⟨hwf, -⟩ := wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      ⟨htk, htst⟩ hpde
  obtain ⟨-, -, htk', ht0D, -, -, htInk1, htInk, htkm1, hlay, -, -, -, -, _, -, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      ⟨htks, htst⟩ hrec3
  obtain ⟨-, -, -, hWms⟩ :=
    chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts ⟨htks, htst⟩
    hrec3 hwf
  obtain ⟨-, hPDE, -⟩ := hrec3 ts ⟨htks, le_rfl⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  have hPk : T'.P (k - 1) = T.P (k - 1) := (hrun.1.params (k - 1) (by omega)).1
  have hNm' : T'.N (k - 1) = T.N (k - 1) := by
    unfold TowerData.N; rw [hPk, hrun.1.base]
  have hN0 : 0 < T.base.N0 := by
    have h1 := hD.base.N0_ge
    rw [hD.base.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hNm : 0 < T'.N (k - 1) := by
    rw [hNm']; unfold TowerData.N; split
    · exact hN0
    · exact Real.exp_pos _
  have hrampk : T'.tIn k + (T'.N (k - 1))⁻¹ ≤ T.t k := by
    rw [htInk, hNm']; have := hSR.ramp_end k hk le_rfl; unfold TowerData.tIn at this; exact this
  have htIn_le : T'.tIn k ≤ ts := by rw [htInk]; exact htkm1.le.trans htks
  have hodeW := WindowKit.lever_shear_zero_on_window_aux_ode T' k ts Rk hRk htIn_le
  have hWc : ContinuousOn (T'.whatD k) (Icc (T.t k) ts) :=
    fun t ht ↦
      ((hodeW t ⟨by rw [htInk]; exact htkm1.le.trans ht.1, ht.2⟩).2.continuousWithinAt).mono
      (Icc_subset_Icc (by rw [htInk]; exact htkm1.le) le_rfl)
  have hramp1 : ∀ u ∈ Icc (T.t k) ts, T'.ramp k u = 1 := by
    intro u hu
    unfold TowerData.ramp; apply Pr.hw.one
    have h1 : (T'.N (k - 1))⁻¹ ≤ u - T'.tIn k := by linarith [hu.1]
    calc (1 : ℝ) = T'.N (k - 1) * (T'.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNm.ne']
      _ ≤ T'.N (k - 1) * (u - T'.tIn k) := mul_le_mul_of_nonneg_left h1 hNm.le
  have hΩc : ContinuousOn (T'.Omega k) (Icc (T.t k) ts) := by
    have h := (continuousOn_const (c := TowerData.sgnAmp * (T'.nu k * (T'.P k).thetaSeed))).mul hWc
    refine h.congr (fun u hu ↦ ?_)
    change T'.Omega k u = TowerData.sgnAmp * (T'.nu k * (T'.P k).thetaSeed) * T'.whatD k u
    unfold TowerData.Omega; rw [ite_eq_right hk0, hramp1 u hu]; ring
  have hΩint : ∀ a b, a ∈ Icc (T.t k) ts → b ∈ Icc (T.t k) ts →
      IntervalIntegrable (fun τ ↦ |T'.Omega k τ|) MeasureTheory.volume a b := by
    intro a b ha hb
    apply ContinuousOn.intervalIntegrable
    exact (hΩc.norm).mono (uIcc_subset_Icc ha hb)
  have hwinInt : ∫ τ in (T.t k)..(min ts ms), |T'.Omega k τ| = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ by
      rw [uIcc_of_le (le_min htks ht0D.le)] at hu
      change |T'.Omega k u| = 0
      rw [hwin0 u hu, abs_zero])]
    exact intervalIntegral.integral_zero
  by_cases hms : ms ≤ ts
  swap
  · push Not at hms
    rw [min_eq_left hms.le] at hwinInt
    rw [hwinInt]; exact hgoalpos.le
  rw [min_eq_right hms] at hwinInt
  have hmsI : ms ∈ Icc (T.t k) ts := ⟨ht0D.le, hms⟩
  have hrunS : IsPartialRun T T' k c βnext ts :=
    Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun
      hSR.t_mono.monotoneOn ⟨htks, htst⟩
      hcf.steerDiff.2
  have hlevel : ∀ u ∈ Icc (T.t k) ts, 0 < inner ℝ (perp (T'.xiN (k + 1) u)) (T'.xiN k u) :=
    fun u hu ↦ (hrec u hu).2.1.2.2.2.1
  have hA4c : 0 < T'.Aflat4 (k + 1) :=
    chain_drive_man_budget_aux_aflat4 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  obtain ⟨-, -, -, hψ100, hAms_le, -⟩ := hWms hms
  have hψ' : T'.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨hΩms, Λf, ηf, hΛcd, hηcd, hid, hbox, -⟩ :=
    reduced_dressed_prefix_aux_sweep Cg Cε T T' k hk hS c βnext ts hrunS
    hms hrec3 hψ0 hψ' hlevel hwf hA4c hτ (hbud hms) (fun u hu ↦
      hcross u ⟨ht0D.le.trans hu.1, hu.2⟩)
  obtain ⟨-, -, hAlo, -, hAkpos⟩ :=
    chain_drive_window_aux_G NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts ⟨htks, htst⟩
    hrec3 ms ⟨ht0D.le, le_min hms le_rfl⟩
  have hAms_pos : 0 < T'.Agrad k ms := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAkpos) hAlo
  set σm := Real.sqrt (κ * T'.Agrad k ms)
  have hσm_pos : 0 < σm := Real.sqrt_pos.2 (mul_pos hκ hAms_pos)
  have hAfk : T'.Aflat k = T.Aflat k := (hlay k le_rfl).2.1
  have hσm_le : σm ≤ Real.exp 0.0032 * T'.sigmaFlat k := by
    have h1 : κ * T'.Agrad k ms ≤ Real.exp 0.0064 * (κ * T'.Aflat k) := by
      rw [hAfk]; have := mul_le_mul_of_nonneg_left hAms_le hκ.le; linarith
    calc σm ≤ Real.sqrt (Real.exp 0.0064 * (κ * T'.Aflat k)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.exp 0.0064) * T'.sigmaFlat k := by
        rw [Real.sqrt_mul (Real.exp_pos _).le]; rfl
      _ = Real.exp 0.0032 * T'.sigmaFlat k := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num
  have hϖ : T'.varpiS k = T'.psi0 (k + 1) * σm := rfl
  have hϖpos : 0 < T'.varpiS k := by rw [hϖ]; exact mul_pos hψ0 hσm_pos
  have hel := helapsed hms
  have hdur : (ts - ms) * σm ≤ Real.exp 0.0032 * 3.8 / T'.psi0 (k + 1) := by
    rw [le_div_iff₀ hψ0]
    have hdt : 0 ≤ ts - ms := by linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσm_le hdt) hψ0.le
    have h3 := mul_le_mul_of_nonneg_left hel (Real.exp_pos (0.0032 : ℝ)).le
    linarith
  obtain ⟨R₁, hR₁, -⟩ := hrunS.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  obtain ⟨hξd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega) ts R₁ hR₁ hwf
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) ts) :=
    fun t ht ↦ (hξd t ht).continuousWithinAt
  obtain ⟨hηd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' k hk ts Rk hRk hHk.wf
  rw [htInk] at hηd
  have hηc : ContinuousOn (T'.xiN k) (Icc (T.t k) ts) :=
    fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc htkm1.le le_rfl)
  have hηne : ∀ u ∈ Icc (T.t k) ts, T'.xiN k u ≠ 0 := by
    intro u hu h0; have := hlevel u hu; rw [h0, inner_zero_right] at this; exact lt_irrefl _ this
  have hperp_c : Continuous (fun v : R2 ↦ perp v) := by
    have : (fun v : R2 ↦ perp v) = fun v ↦ Jop v := by
      funext v; ext j; fin_cases j <;> simp [Jop, perp, e, EuclideanSpace.inner_single_left]
    rw [this]; exact Jop.continuous
  have hnc : ContinuousOn (fun u ↦ ‖T'.xiN k u‖) (Icc (T.t k) ts) := hηc.norm
  have hunit : ContinuousOn (fun u ↦ (‖T'.xiN k u‖)⁻¹ • T'.xiN k u) (Icc (T.t k) ts) :=
    (hnc.inv₀ (fun u hu ↦ (norm_pos_iff.2 (hηne u hu)).ne')).smul hηc
  have hden_eq : ∀ u, inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) =
      T'.khat k u := fun u ↦ rfl
  have hkhat_pos : ∀ u ∈ Icc (T.t k) ts, 0 < T'.khat k u := by
    intro u hu
    rw [← hden_eq, real_inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (hηne u hu))) (hlevel u hu)
  have hCc : ContinuousOn (T'.childC k) (Icc (T.t k) ts) := by
    have hnum : ContinuousOn (fun u ↦
        T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) u) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
        (Icc (T.t k) ts) := continuousOn_const.mul (ContinuousOn.inner hξc hunit)
    have hden : ContinuousOn (fun u ↦
        inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u))
        (Icc (T.t k) ts) := ContinuousOn.inner (hperp_c.comp_continuousOn hξc) hunit
    unfold TowerData.childC
    exact hnum.div hden (fun u hu ↦ by rw [hden_eq]; exact (hkhat_pos u hu).ne')
  set Rf : ℝ → ℝ := fun u ↦ σm * (Λf u * T'.childC k u + ηf u) with hRf
  have hRc : ContinuousOn Rf (Icc ms ts) :=
    continuousOn_const.mul
      ((hΛcd.continuousOn.mul (hCc.mono (Icc_subset_Icc ht0D.le le_rfl))).add hηcd.continuousOn)
  have hderiv : ∀ u ∈ Ioo ms ts,
      HasDerivAt (T'.childC k) (T'.psi0 (k + 1) * (T'.Omega k u + Rf u)) u := by
    intro u hu
    obtain ⟨hdiff, heq⟩ := hid u hu
    rw [hΩms, sub_zero] at heq
    have hd : deriv (T'.childC k) u = T'.psi0 (k + 1) * (T'.Omega k u + Rf u) := by
      have h1 : deriv (T'.childC k) u / T'.varpiS k = T'.Omega k u / σm +
          (Λf u * T'.childC k u + ηf u) := by
        linarith
      rw [div_eq_iff hϖpos.ne'] at h1
      rw [h1, hϖ]; simp only [hRf]; field_simp
    rw [← hd]; exact hdiff.hasDerivAt
  have hint : IntervalIntegrable (fun u ↦ T'.psi0 (k + 1) * (T'.Omega k u + Rf u))
      MeasureTheory.volume ms ts := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hms]
    exact continuousOn_const.mul ((hΩc.mono (Icc_subset_Icc ht0D.le le_rfl)).add hRc)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hms
      (hCc.mono (Icc_subset_Icc ht0D.le le_rfl)) hderiv hint
  have hΩi : IntervalIntegrable (T'.Omega k) MeasureTheory.volume ms ts := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hms]; exact hΩc.mono
        (Icc_subset_Icc ht0D.le le_rfl)
  have hRi : IntervalIntegrable Rf MeasureTheory.volume ms ts := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hms]; exact hRc
  have hsplit : ∫ u in ms..ts, T'.psi0 (k + 1) * (T'.Omega k u + Rf u) =
      T'.psi0 (k + 1) * ((∫ u in ms..ts, T'.Omega k u) + ∫ u in ms..ts, Rf u) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hΩi hRi]
  have hΩeq : ∫ u in ms..ts, T'.Omega k u =
      (T'.childC k ts - T'.childC k ms) / T'.psi0 (k + 1) - ∫ u in ms..ts, Rf u := by
    have := hFTC; rw [hsplit] at this
    rw [eq_sub_iff_add_eq, eq_div_iff hψ0.ne']
    linarith
  have hRbd : ∀ u ∈ Icc ms ts, |Rf u| ≤ 2.2e-3 * σm := by
    intro u hu
    have hC7 : |T'.childC k u| ≤ 7 := ((hbud hms) u hu).1
    obtain ⟨hb1, hb2⟩ := hbox u hu
    have hΛη : |Λf u| ≤ 3.0e-4 ∧ |ηf u| ≤ 5e-11 := by
      rcases Nat.lt_or_ge k 2 with h1 | h2
      · exact hb1 (by omega)
      · obtain ⟨ha, hb⟩ := hb2 h2; exact ⟨ha.trans (by norm_num), hb.trans (by norm_num)⟩
    have h1 : |Λf u * T'.childC k u + ηf u| ≤ 3.0e-4 * 7 + 5e-11 := by cega
    change |σm * (Λf u * T'.childC k u + ηf u)| ≤ _
    rw [abs_mul, abs_of_pos hσm_pos]
    linarith [mul_le_mul_of_nonneg_left h1 hσm_pos.le]
  have hRint : |∫ u in ms..ts, Rf u| ≤ 2.2e-3 * σm * (ts - ms) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ms) (b := ts)
        (C := 2.2e-3 * σm) (f := Rf)
      (fun u hu ↦ by
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le hms] at hu
        exact hRbd u ⟨hu.1.le, hu.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ ts - ms)] at this
    exact this
  have hCms : T'.childC k ms = T'.psi0 (k + 1) := by
    have := hrunS.2.2.2.2.2.2.2.1 hms
    rw [this]; unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]; ring
  have hCts : T'.childC k ts ≤ 4.2 / 0.991 := by
    have hkh := hkhat ts ⟨hms, le_rfl⟩
    have hkpos := hkhat_pos ts ⟨htks, le_rfl⟩
    have hne := hηne ts ⟨htks, le_rfl⟩
    have hun : ‖(‖T'.xiN k ts‖)⁻¹ • T'.xiN k ts‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 hne).ne']
    have hnum : T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) ts) ((‖T'.xiN k ts‖)⁻¹ • T'.xiN k ts) ≤
        4.2 := by
      have h1 := real_inner_le_norm (T'.xiN (k + 1) ts) ((‖T'.xiN k ts‖)⁻¹ • T'.xiN k ts)
      rw [hun, mul_one] at h1
      exact (mul_le_mul_of_nonneg_left h1 hψ0.le).trans hW3
    unfold TowerData.childC
    rw [hden_eq, div_le_div_iff₀ hkpos (by norm_num)]
    have : T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) ts) ((‖T'.xiN k ts‖)⁻¹ • T'.xiN k ts) *
        0.991 ≤ 4.2 * 0.991 :=
      mul_le_mul_of_nonneg_right hnum (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hkh (by norm_num : (0 : ℝ) ≤ 4.2)]
  have hman : ∫ τ in ms..ts, |T'.Omega k τ| = ∫ τ in ms..ts, T'.Omega k τ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hms] at hu
    exact abs_of_nonneg (hcf.leverClock u ⟨by rw [htk']; exact ht0D.le.trans hu.1, hu.2⟩).1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hΩint _ _ ⟨le_rfl, htks⟩ hmsI)
      (hΩint _ _ hmsI ⟨htks, le_rfl⟩)
  rw [← hadd, hwinInt, zero_add, hman, hΩeq, hCms]
  have he : Real.exp 0.0032 ≤ 1.0033 := by cega
  have hR' : -(∫ u in ms..ts, Rf u) ≤ 2.2e-3 * (Real.exp 0.0032 * 3.8 / T'.psi0 (k + 1)) := by
    have h1 := (neg_le_abs _).trans hRint
    have h2 : 2.2e-3 * σm * (ts - ms) = 2.2e-3 * ((ts - ms) * σm) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdur (by norm_num))
  have hKψ : Real.exp 0.0032 * 3.8 / T'.psi0 (k + 1) * T'.psi0 (k + 1) = Real.exp 0.0032 * 3.8 :=
    div_mul_cancel₀ _ hψ0.ne'
  have h1 : -(∫ u in ms..ts, Rf u) * T'.psi0 (k + 1) ≤ 2.2e-3 * (Real.exp 0.0032 * 3.8) := by
    have := mul_le_mul_of_nonneg_right hR' hψ0.le
    rw [mul_assoc, hKψ] at this; exact this
  rw [le_div_iff₀ hψ0, sub_mul, div_mul_cancel₀ _ hψ0.ne']
  have hc : (4.2 : ℝ) / 0.991 ≤ 4.239 := by norm_num
  linarith [hCts, he, h1, hψ0, hc]

/-- The strain felt by the child on the stage is at most `2.2 + 5.7 / psi0 (k + 1)`. -/
theorem stage_strain_bound {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hW3 : T'.psi0 (k + 1) * ‖T'.xiN (k + 1) ts‖ ≤ 4.2)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hwf : (T'.bg (k + 1) ts).WellFormed)
    (hcross : ∀ s ∈ Icc (T.t k) ts, T'.LeverCross (T'.epsJ Cε) k s)
    (hbud : T'.manStart (k + 1) ≤ ts → ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) ts)
    (hτ : ∀ u ∈ Icc (T.t k) ts, |T'.tauTilt k u| < Real.pi / 2)
    (hkhat : ∀ u ∈ Icc (T'.manStart (k + 1)) ts, 0.991 ≤ T'.khat k u)
    (hcf : TowerEstimates.TowerData.ClassFacts T' k ts) :
    T'.strain (k + 1) (T.t k) ts ≤ 2.2 + 5.7 / T'.psi0 (k + 1) := by
  have hrec' : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧
      StageJets Cε T' k s :=
    fun s hs ↦ ⟨(hrec s hs).1, (hrec s hs).2.2.1, (hrec s hs).2.2.2.2⟩
  obtain ⟨_, hk, _, _, htks, htst, _, _, _, hlay, -, -, -, hψpos, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec'
  have hCDW := chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec' hwf
  have hsweep := chain_drive_window_sweep NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec' hwf
  have hold := stage_strain_bound_aux_older NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts helapsed hrec'
    hCDW.2.1 hsweep
  have hwin0 : ∀ u ∈ Icc (T.t k) (min ts (T'.manStart (k + 1))), T'.Omega k u = 0 :=
    fun u hu ↦ (hCDW.1 u hu).2.1
  have hlev := stage_strain_bound_aux_lever NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
      hrec hW3 hcross hbud hτ
    hkhat hcf hwin0
  have hSR := hD.state.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.t i ≤ T.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hti 0 k (Nat.zero_le k) le_rfl
  have htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ by
    change T'.t (m - 1) ≤ T.t k; rw [(hlay (m - 1) (by omega)).2.2.1]; exact hti (m - 1) k
        (by omega) le_rfl
  have hcont := stage_strain_bound_aux_older_aux_cont T k βnext c T' t₁ hrun ht0 htin
  have hcI : ∀ i, i ≤ k → ContinuousOn (fun τ ↦ |T'.Omega i τ|) (Icc (T.t k) ts) := fun i hi ↦
    continuous_abs.comp_continuousOn ((hcont i hi).mono (Icc_subset_Icc le_rfl htst))
  have hF : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range k, |T'.Omega i τ|) volume (T.t k) ts :=
    (continuousOn_finsetSum (Finset.range k) (fun i hi ↦
      hcI i (Finset.mem_range.mp hi).le)).intervalIntegrable_of_Icc htks
  have hG : IntervalIntegrable (fun τ ↦ |T'.Omega k τ|) volume (T.t k) ts :=
    (hcI k le_rfl).intervalIntegrable_of_Icc htks
  have hsplit : T'.strain (k + 1) (T.t k) ts = T'.strain k (T.t k) ts + ∫ τ in (T.t k)..ts,
      |T'.Omega k τ| := by
    change (∫ τ in (T.t k)..ts, ∑ i ∈ Finset.range (k + 1), |T'.Omega i τ|) =
      (∫ τ in (T.t k)..ts, ∑ i ∈ Finset.range k, |T'.Omega i τ|) +
        ∫ τ in (T.t k)..ts, |T'.Omega k τ|
    rw [← intervalIntegral.integral_add hF hG]
    exact intervalIntegral.integral_congr fun u _ ↦ Finset.sum_range_succ _ _
  rw [hsplit]
  have hmono : 5.6 / T'.psi0 (k + 1) ≤ 5.7 / T'.psi0 (k + 1) :=
    div_le_div_of_nonneg_right (by norm_num) hψpos.le
  rcases le_or_gt (T'.manStart (k + 1)) ts with hms | hlt
  · have hψle : T'.psi0 (k + 1) ≤ 1 / 100 := (hCDW.2.2.2 hms).2.2.2.1
    have hgap : (0.1 : ℝ) ≤ 5.7 / T'.psi0 (k + 1) - 5.6 / T'.psi0 (k + 1) := by
      rw [← sub_div, le_div_iff₀ hψpos]; nlinarith
    linarith [hold.1]
  · linarith [hold.2 hlt.le]

/-- Everything the next state is assembled from: the stage hypotheses, the landed run with its hump
length in `[1.47, 1.60]`, an overrun past the landing with its records, the records at the landing,
the built child, its threshold, jets, kinematics, propagator bounds, landed windows, strain, birth,
gain and a smooth stirrer. -/
structure StateNextInputs {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : ControlMember flatScheme) (ε : ℝ) : Prop where
  /-- The stage hypotheses. -/
  hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext
  /-- The landed run. -/
  run : T.IsStageRun flatScheme T' k c βnext
  /-- The base satisfies `BaseOK`. -/
  baseOK : T'.BaseOK
  /-- The child's tilt is at most `1/800`. -/
  psi0_small : T'.psi0 (k + 1) ≤ 1 / 800
  /-- The selected hump length lies in `[1.47, 1.60]`. -/
  D_mem : c.D ∈ Icc (1.47 : ℝ) 1.60
  /-- The child's `Λ` is the log of its parked growth. -/
  lam : (T'.P (k + 1)).Λ = Real.log (T'.growth (k + 1) (T'.t (k + 1)))
  /-- The margin `ε` is positive. -/
  ε_pos : 0 < ε
  /-- The run extends as a partial run past its landing. -/
  overrun : IsPartialRun T T' k c βnext (T'.t (k + 1) + ε)
  /-- The records hold up to the end of the overrun. -/
  records : ∀ s ∈ Icc (T.t k) (T'.t (k + 1) + ε), StageRecords Cg Cε T T' k s
  /-- The stage PDE facts hold at the end of the stage. -/
  pdeAt : StagePDE Cg T' k (T'.t (k + 1))
  /-- The stage size records hold at the end of the stage. -/
  sizesAt : StageSizes Cg T' k (T'.t (k + 1))
  /-- The stage jet records hold at the end of the stage. -/
  jetsAt : StageJets Cε T' k (T'.t (k + 1))
  /-- The jet errors satisfy the budget `Abs10UpTo`. -/
  abs10At : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)
  /-- The class facts hold up to the end of the stage. -/
  clsAt : TowerEstimates.TowerData.ClassFacts T' k (T'.t (k + 1))
  /-- Every layer up to `k` satisfies `IntervalL` over its life. -/
  LAt : ∀ m, 1 ≤ m → m ≤ k → T'.IntervalL m (T'.tIn m) (T'.t (k + 1))
  /-- The child is built. -/
  child : T'.ChildBuiltAt Cg (k + 1)
  /-- The child's frequency is above the threshold. -/
  Nthr : NStar βnext ≤ T'.N (k + 1)
  /-- The child satisfies the amplitude bound of chapter 07 for every recipe. -/
  amp : ∀ R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))),
    T'.IsKinOn (k + 1) (T'.t (k + 1)) R → Layer.AmpBound (T'.P (k + 1)) R
  /-- The child satisfies the site jet bounds at the end of the stage. -/
  jetk1 : SiteJetBounds T' (T'.epsJ Cε) (k + 1) (T'.t (k + 1))
  /-- The child has a recipe with growth in `[0, 2 θpark / θseed]` and the stage constants. -/
  kin1 : ∃ R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))),
    T'.IsKinOn (k + 1) (T'.t (k + 1)) R ∧
    (∀ t' ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)),
      0 ≤ R.growth t' ∧ R.growth t' * (T'.P (k + 1)).thetaSeed ≤ 2 * (T'.P (k + 1)).thetaPark) ∧
    ∃ K : S4Const, S4Hyp R (T'.P (k + 1)) K ∧
      GaugeHyp κ (T'.P (k + 1)) (T'.bg (k + 1) (T'.t (k + 1))) K (T'.N k) (Cg (T'.P (k + 1)).β) ∧
      Layer.S4GlobalHyp (T'.bg (k + 1) (T'.t (k + 1))) (T'.P (k + 1)) K
  /-- The child satisfies Hypothesis H1 with a constant at most half its gauge. -/
  H1own1 : ∃ C : ℝ, 0 < C ∧ 2 * C ≤ (T'.P (k + 1)).gauge (Cg (T'.P (k + 1)).β) ∧
    T'.H1m (k + 1) C (T'.t (k + 1))
  /-- The landed windows of the parent and the child. -/
  W : T'.whatD (k + 1) (T'.t (k + 1)) = 0 ∧
    T'.clock k (T'.t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
    T'.delta k (T'.t (k + 1)) ∈ Icc (0.175 * T'.psi0 (k + 1)) (0.311 * T'.psi0 (k + 1)) ∧
    T'.psi0 (k + 1) * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ ∈ Icc (3.2 : ℝ) 5.7 ∧
    T'.slow k (T'.t (k + 1)) ≤ 3.8 ∧
    T'.t (k + 1) - T.t k ≤ T.varsigma k ∧
    (T'.xiN (k + 1) (T'.t (k + 1)) = (T'.xiN (k + 1) (T'.t (k + 1)) 1) • e 1 ∧
      0 < T'.xiN (k + 1) (T'.t (k + 1)) 1)
  /-- The strain felt by the child. -/
  strainOwn : T'.strain (k + 1) (T.t k) (T'.t (k + 1)) ≤ 2.2 + 5.7 / T'.psi0 (k + 1)
  /-- The birth record of the child. -/
  birth : ∃ tv : ℝ, T'.tIn (k + 1) < tv ∧ tv < T'.t (k + 1) ∧
    (∀ t' ∈ Icc (T'.tIn (k + 1)) (T'.tIn (k + 1) + (T'.N ((k + 1) - 1))⁻¹),
      ‖T'.Rhat (k + 1) t' (T'.tIn (k + 1))‖ ≤ Real.exp 3) ∧
    MonotoneOn (T'.growth (k + 1)) (Icc tv (T'.t (k + 1))) ∧
    (∀ t' ∈ Ico tv (T'.t (k + 1)), 0 < T'.whatD (k + 1) t') ∧
    T'.whatD (k + 1) (T'.t (k + 1)) = 0 ∧ Real.exp (T'.P (k + 1)).Λ =
      T'.growth (k + 1) (T'.t (k + 1))
  /-- The gain of the child. -/
  gain : 0 < T'.growth (k + 1) (T'.t (k + 1)) ∧ 0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ (T'.P (k + 1)).Λ
  /-- The stirrer is smooth through the overrun. -/
  smooth : ContDiffOn ℝ ∞ T'.ψ (Icc (T.t k) (T'.t (k + 1) + ε))

end Tower
end BoussinesqBlowup
