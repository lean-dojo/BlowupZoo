/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv.Energy

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.BackgroundRows
import CAS.CEGA

/-!
# The structured rate gauge and the error rows of the fan

Defines the gauge `LayersStructGauge` on the structured rates of the layers. Every layer has
`N^(-3β/2) sqrt (Aflat m) ≤ C psi0 (m + 1)^2` (`fan_err_rows_aux_size`), from the flat values of
the new layer and the lower bounds on the tilts from stage `2` on. For the layers that can afford
the order this bounds the time derivatives of the difference between the site gradients and their
structured parts (`fan_err_rows`). The derivatives of matrix and vector valued functions are
bounded by those of their entries.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- The structured rate gauge at order `j`: every layer has time rows with rates `L` and `Ls`
bounded by `K Kreg (log N_m)^E N_{m-1}^3`, plus `psi0 sigmaFlat` for `Ls`. -/
@[expose] def LayersStructGauge (Cg : ℝ → ℝ) (T : TowerData κ Pr) (j : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ m, 1 ≤ m → ∃ L Ls : ℝ, rate T Cg m ≤ L ∧
    L ≤ K * (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^
      EregS7 Pr Cg j (T.P m).β * T.N (m - 1) ^ 3) ∧
    Ls ≤ K * (Layer.Kreg j (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg j (T.P m).β *
      T.N (m - 1) ^ 3 +
      T.psi0 (m + 1) * T.sigmaFlat m) ∧
    LayerTimeRows Cg T j m L Ls

/-- `(a + b)^i ≤ 2^i (a^i + b^i)` for `a, b ≥ 0`. -/
theorem fan_err_rows_aux_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (i : ℕ) :
    (a + b) ^ i ≤ 2 ^ i * (a ^ i + b ^ i) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ i ≤ (2 * b) ^ i := by gcongr; linarith
      _ = 2 ^ i * b ^ i := by rw [mul_pow]
      _ ≤ 2 ^ i * (a ^ i + b ^ i) := by cas
  · calc (a + b) ^ i ≤ (2 * a) ^ i := by gcongr; linarith
      _ = 2 ^ i * a ^ i := by rw [mul_pow]
      _ ≤ 2 ^ i * (a ^ i + b ^ i) := by cas

/-- `u^i ≤ 1 + u^(M + 1)` for `i ≤ M + 1`. -/
theorem fan_err_rows_aux_pow_le (u : ℝ) (hu : 0 ≤ u) (i M : ℕ) (hi : i ≤ M + 1) :
    u ^ i ≤ 1 + u ^ (M + 1) := by
  rcases le_total u 1 with h | h
  · have : u ^ i ≤ 1 := pow_le_one₀ hu h
    linarith [pow_nonneg hu (M + 1)]
  · have : u ^ i ≤ u ^ (M + 1) := pow_le_pow_right₀ h hi
    linarith

/-- Every flat value is at least `1`. -/
theorem fan_err_rows_aux_Aflat_ge (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (m : ℕ) :
    1 ≤ T.Aflat m := by
  have hSR := hT.state (m + 1) (by omega)
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.Aflat 0 = T.base.A0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge),
      div_mul_cancel₀ _ T.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ m + 1 → (1e10 : ℝ) ^ i * T.base.A0 ≤ T.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.Aflat (i + 1) = T.rho (i + 1) * T.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have h1 := hAind m (by omega)
  have h2 : (1 : ℝ) ≤ (1e10 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  nlinarith [T.base.A0_ge]

/-- From stage `2` on, `Aflat (k + 1) ≤ 5.7 N^β / psi0` for the new layer, with positive tilt and
steering. -/
private theorem fan_err_rows_aux_size3a (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    T.Aflat (k + 1) ≤ 5.7 * (T.P (k + 1)).N ^ (T.P (k + 1)).β / (T.P (k + 1)).psi0 ∧
      0 < (T.P (k + 1)).psi0 ∧ 0 < (T.P (k + 1)).steer := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hκ, -⟩ := hT.klog
  obtain ⟨hSR, _⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  set p : LayerParams := T.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hNk : T.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hAge1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.Aflat i :=
    fun i _ ↦ fan_err_rows_aux_Aflat_ge NStar T hT.toCore i
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.frakA i := fun i hi ↦ by
    unfold TowerData.frakA; exact mul_pos hκ (lt_of_lt_of_le one_pos (hAge1 i hi))
  have hm0pos : 0 < m0r + β := by linarith
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
    unfold LayerParams.thetaSeed
    rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
      rw [hNdef]; unfold LayerParams.N; rw [← Real.exp_mul, ← hβdef, ← hm0r]; congr 1; field_simp,
          ← Real.rpow_add hNpos]
    congr 1; ring
  have hramp : T.ramp (k + 1) (T.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.N k := by
      simp only [TowerData.N, show k ≠ 0 by omega, ↓reduceIte]; unfold LayerParams.N;
          exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.N k)⁻¹ ≤ T.t (k + 1) - T.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.N k * (T.N k)⁻¹ := by field_simp
      _ ≤ T.N k * (T.t (k + 1) - T.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hTheta : |T.Theta (k + 1) (T.t (k + 1))| ≤ N ^ (β - 1) := by
    unfold TowerData.Theta
    have hseedpos : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
          (by unfold LayerParams.N; exact Real.exp_pos _) _
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, ← hexpΛ]
    refine mul_le_mul_of_nonneg_left ?_ hseedpos.le
    rcases eq_or_ne (T.growth (k + 1) (T.t (k + 1))) 0 with hz | hz
    · rw [hz, abs_zero]; exact (Real.exp_pos _).le
    · rw [hlam, Real.exp_log_eq_abs hz]
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have hψ₀pos : 0 < p.psi0 := by
    unfold LayerParams.psi0; exact mul_pos hst (Real.rpow_pos_of_pos p.aPrev_pos _)
  have hxiN : ‖T.xiN (k + 1) (T.t (k + 1))‖ ≤ 5.7 / p.psi0 := by
    have hW := (hSR.W3_stretch (k + 1) (by omega) le_rfl).2
    rw [le_div_iff₀ hψ₀pos]; unfold TowerData.psi0 at hW; rw [← hp] at hW; linarith
  have hAnew : T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
    calc |T.Theta (k + 1) (T.t (k + 1))| * (N * ‖T.xiN (k + 1) (T.t (k + 1))‖)
        ≤ N ^ (β - 1) * (N * (5.7 / p.psi0)) :=
          mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
            (Real.rpow_nonneg hNpos.le _)
      _ = 5.7 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
      _ = 5.7 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
  exact ⟨hAnew, hψ₀pos, hst⟩

/-- From stage `2` on, the tilts are at least `27.6 rho k^(-1/2)` and `52.8 rho (k + 1)^(-1/2)`. -/
private theorem fan_err_rows_aux_size3b (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    27.6 * T.rho k ^ (-(1 / 2 : ℝ)) ≤ (T.P (k + 1)).psi0 ∧
      52.8 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) ≤ T.psi0 (k + 2) ∧ 0 < T.psi0 (k + 2) := by
  have hk : 1 ≤ k := by omega
  obtain ⟨hκ, -⟩ := hT.klog
  obtain ⟨hSR, hPDE⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  set p : LayerParams := T.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hAge1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.Aflat i :=
    fun i _ ↦ fan_err_rows_aux_Aflat_ge NStar T hT.toCore i
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.frakA i := fun i hi ↦ by
    unfold TowerData.frakA; exact mul_pos hκ (lt_of_lt_of_le one_pos (hAge1 i hi))
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have haPrev : p.aPrev ≤ 8 * T.frakA k := by
    rw [hp, (hSR.sched (k + 1) (by omega) le_rfl).2, Nat.add_sub_cancel]
    unfold TowerData.frakA
    have hman := hSR.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hman
    have hAw := (hPDE.L k hk (by omega)).A_window (T.manStart (k + 1))
      ⟨(show T.tIn k ≤ T.t k from by
          unfold TowerData.tIn
          exact (hSR.t_mono.le_iff_le (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)).2 (Nat.sub_le k 1)).trans hman.1.le,
        hman.2.le⟩ hman.1.le
    calc κ * T.Agrad k (T.manStart (k + 1)) ≤
          κ * (8 * T.Aflat k) := mul_le_mul_of_nonneg_left hAw.2 hκ.le
      _ = 8 * (κ * T.Aflat k) := by ring
  have hFk := hfrakApos k (by omega)
  have h8 : (8 * T.frakA k) ^ (-(1 / 3 : ℝ)) = T.frakA k ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [Real.mul_rpow (by norm_num) hFk.le,
      show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)];
            norm_num [Real.rpow_neg_one]]
    ring
  have hψlow : p.steer * T.frakA k ^ (-(1 / 3 : ℝ)) / 2 ≤ p.psi0 := by
    unfold LayerParams.psi0
    rw [mul_div_assoc, ← h8]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p.aPrev_pos haPrev (by norm_num)) hst.le
  have hsteer : p.steer = 55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hcancel : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by cas
  have hψk : 27.6 * T.rho k ^ (-(1 / 2 : ℝ)) ≤ p.psi0 := by
    refine le_trans ?_ hψlow
    rw [hsteer]
    have : 55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) * T.frakA k ^
        (-(1 / 3 : ℝ)) / 2 =
        27.6 * T.rho k ^ (-(1 / 2 : ℝ)) *
          (T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ))) := by ring
    rw [this, hcancel, mul_one]
  have hψS : T.psi0Sched (k + 2) = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by
    unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR
    rw [ite_eq_right (by omega), show k + 2 - 1 = k + 1 by omega]
    have hF' := hfrakApos (k + 1) le_rfl
    calc 55.2 * T.frakA (k + 1) ^ (1 / 3 : ℝ) * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          T.frakA (k + 1) ^ (-(1 / 3 : ℝ))
        = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) *
          (T.frakA (k + 1) ^ (1 / 3 : ℝ) * T.frakA (k + 1) ^ (-(1 / 3 : ℝ))) := by ring
      _ = 55.2 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hF']; norm_num
  obtain ⟨_, -⟩ := hT.state (k + 2) (by omega)
  have hsz :=
    (TowerEstimates.TowerData.schedule_sizes T (k + 2) Cg
        (hT.state (k + 2) (by omega))).1 (k + 2)
      (by omega) le_rfl
  obtain ⟨hψ2pos, -, hψ2lo, -⟩ := hsz
  have hρ1 : (1e10 : ℝ) ≤ T.rho (k + 1) := hSR.S7_rho (k + 1) (by omega) le_rfl
  have hρ1pos : 0 < T.rho (k + 1) := lt_of_lt_of_le (by norm_num) hρ1
  have hexp : (0.958 : ℝ) ≤ Real.exp (-0.042) := by cega
  have hψ2 : 52.8 * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) ≤ T.psi0 (k + 2) := by
    rw [hψS] at hψ2lo
    have h0 : 0 ≤ T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ1pos.le _
    nlinarith
  exact ⟨hψk, hψ2, hψ2pos⟩

/-- From stage `2` on, `N^(-3β/2) sqrt (Aflat (k + 1)) ≤ psi0 (k + 2)^2`. -/
private theorem fan_err_rows_aux_size3 (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk2 : 2 ≤ k) :
    T.N (k + 1) ^ (-(3 / 2 * (T.P (k + 1)).β)) * Real.sqrt (T.Aflat (k + 1)) ≤
      T.psi0 (k + 2) ^ 2 := by
  have hk : 1 ≤ k := by omega
  obtain ⟨_, -⟩ := hT.klog
  obtain ⟨hSR, _⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, hsched⟩ := hT.params k hk
  obtain ⟨hAnew, hψ₀pos, -⟩ := fan_err_rows_aux_size3a NStar Cg T hT k hk2
  obtain ⟨hψk, hψ2, hψ2pos⟩ := fan_err_rows_aux_size3b NStar Cg T hT k hk2
  set p : LayerParams := T.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hNk : T.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hρk : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk (by omega)
  have hρkpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρk
  have hρ1 : (1e10 : ℝ) ≤ T.rho (k + 1) := hSR.S7_rho (k + 1) (by omega) le_rfl
  have hρ1pos : 0 < T.rho (k + 1) := lt_of_lt_of_le (by norm_num) hρ1
  have hAk1pos : 0 < T.Aflat (k + 1) := hSR.Aflat_pos (k + 1) le_rfl
  have hrho1 : T.rho (k + 1) = T.Aflat (k + 1) / T.Aflat k := by rfl
  have hAk_ge : T.rho k ≤ T.Aflat k := by
    have hkm : T.Aflat k = T.rho k * T.Aflat (k - 1) := by
      unfold TowerData.rho; rw [div_mul_cancel₀ _ (hSR.Aflat_pos (k - 1) (by omega)).ne']
    rw [hkm]
    have := fan_err_rows_aux_Aflat_ge NStar T hT.toCore (k - 1)
    nlinarith
  have hρhalf : T.rho k ^ (-(1 / 2 : ℝ)) * T.rho k ^ (1 / 2 : ℝ) = 1 := by cas
  have hinvψ : 1 / p.psi0 ≤ T.rho k ^ (1 / 2 : ℝ) / 27.6 := by
    rw [div_le_div_iff₀ hψ₀pos (by norm_num)]
    have h0 : 0 ≤ T.rho k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρkpos.le _
    calc 1 * 27.6 = 27.6 * T.rho k ^ (-(1 / 2 : ℝ)) * T.rho k ^
          (1 / 2 : ℝ) := by rw [mul_assoc, hρhalf]; ring
      _ ≤ p.psi0 * T.rho k ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hψk h0
      _ = T.rho k ^ (1 / 2 : ℝ) * p.psi0 := mul_comm _ _
  set x : ℝ := N ^ (-β) * T.Aflat (k + 1) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hAk1pos.le
  have hNβ : 0 < N ^ β := Real.rpow_pos_of_pos hNpos _
  have hxle : x ≤ 0.207 * T.rho k ^ (1 / 2 : ℝ) := by
    rw [hxdef]
    have h1 : N ^ (-β) * T.Aflat (k + 1) ≤ 5.7 / p.psi0 := by
      rw [Real.rpow_neg hNpos.le, inv_mul_le_iff₀ hNβ]
      calc T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := hAnew
        _ = N ^ β * (5.7 / p.psi0) := by ring
    have h2 : 5.7 / p.psi0 = 5.7 * (1 / p.psi0) := by ring
    rw [h2] at h1
    have h0 := Real.rpow_nonneg hρkpos.le (1 / 2 : ℝ)
    calc N ^ (-β) * T.Aflat (k + 1) ≤ 5.7 * (1 / p.psi0) := h1
      _ ≤ 5.7 * (T.rho k ^ (1 / 2 : ℝ) / 27.6) := mul_le_mul_of_nonneg_left hinvψ (by norm_num)
      _ ≤ 0.207 * T.rho k ^ (1 / 2 : ℝ) := by
        calc
          5.7 * (T.rho k ^ (1 / 2 : ℝ) / 27.6) =
              (5.7 / 27.6) * T.rho k ^ (1 / 2 : ℝ) := by ring
          _ ≤ 0.207 * T.rho k ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (by norm_num) h0
  have hx32 : x ^ (3 / 2 : ℝ) ≤ T.Aflat k := by
    have hρ1' : (1 : ℝ) ≤ T.rho k := by linarith
    have h1 : x ^ (3 / 2 : ℝ) ≤ (0.207 * T.rho k ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0 hxle (by norm_num)
    have h2 : (0.207 * T.rho k ^ (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        0.207 ^ (3 / 2 : ℝ) * T.rho k ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρkpos.le _),
          ← Real.rpow_mul hρkpos.le]; norm_num
    have h3 : (0.207 : ℝ) ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h4 : T.rho k ^ (3 / 4 : ℝ) ≤ T.rho k ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hρ1' (by norm_num)
    rw [Real.rpow_one] at h4
    have h5 : 0 ≤ T.rho k ^ (3 / 4 : ℝ) := Real.rpow_nonneg hρkpos.le _
    calc x ^ (3 / 2 : ℝ) ≤ 0.207 ^ (3 / 2 : ℝ) * T.rho k ^ (3 / 4 : ℝ) := by rw [← h2]; exact h1
      _ ≤ 1 * T.rho k := mul_le_mul h3 h4 h5 (by norm_num)
      _ ≤ T.Aflat k := by rw [one_mul]; exact hAk_ge
  have hlhs : N ^ (-(3 / 2 * β)) * Real.sqrt (T.Aflat (k + 1)) =
      x ^ (3 / 2 : ℝ) / T.Aflat (k + 1) := by
    rw [hxdef, Real.mul_rpow (Real.rpow_nonneg hNpos.le _) hAk1pos.le, ← Real.rpow_mul hNpos.le,
      show -β * (3 / 2 : ℝ) = -(3 / 2 * β) by ring, Real.sqrt_eq_rpow,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hAk1pos, Real.rpow_one]
    field_simp
  rw [hNk, hlhs]
  have hstep : x ^ (3 / 2 : ℝ) / T.Aflat (k + 1) ≤ 1 / T.rho (k + 1) := by
    rw [hrho1, one_div, inv_div]
    exact div_le_div_of_nonneg_right hx32 hAk1pos.le
  refine hstep.trans ?_
  have hρinv : T.rho (k + 1) ^ (-(1 / 2 : ℝ)) * T.rho (k + 1) ^ (-(1 / 2 : ℝ)) =
      1 / T.rho (k + 1) := by
    rw [← Real.rpow_add hρ1pos, show (-(1 / 2 : ℝ)) + -(1 / 2) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
  have h0 : 0 ≤ T.rho (k + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρ1pos.le _
  calc 1 / T.rho (k + 1) = T.rho (k + 1) ^ (-(1 / 2 : ℝ)) * T.rho (k + 1) ^
        (-(1 / 2 : ℝ)) := hρinv.symm
    _ ≤ (52.8 * T.rho (k + 1) ^ (-(1 / 2 : ℝ))) * (52.8 * T.rho (k + 1) ^ (-(1 / 2 : ℝ))) := by
      nlinarith [mul_nonneg h0 h0]
    _ ≤ T.psi0 (k + 2) * T.psi0 (k + 2) := mul_le_mul hψ2 hψ2 (by positivity) hψ2pos.le
    _ = T.psi0 (k + 2) ^ 2 := by ring

/-- There is `C ≥ 1` with `N^(-3β/2) sqrt (Aflat m) ≤ C psi0 (m + 1)^2` for every layer. -/
private theorem fan_err_rows_aux_size (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, 1 ≤ m →
      T.N m ^ (-(3 / 2 * (T.P m).β)) * Real.sqrt (T.Aflat m) ≤ C * T.psi0 (m + 1) ^ 2 := by
  have hpos := (fan_sched NStar T hT.toCore).pos
  set v : ℕ → ℝ := fun m ↦ T.N m ^ (-(3 / 2 * (T.P m).β)) * Real.sqrt (T.Aflat m) /
      T.psi0 (m + 1) ^ 2 with hv
  refine ⟨max 1 (max (v 1) (v 2)), le_max_left _ _, fun m hm ↦ ?_⟩
  have hψ : 0 < T.psi0 (m + 1) := (hpos m).1
  have hself : T.N m ^ (-(3 / 2 * (T.P m).β)) * Real.sqrt (T.Aflat m) =
      v m * T.psi0 (m + 1) ^ 2 := by
    simp only [hv]; field_simp
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · rw [hself]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
          (by positivity)
    · rw [hself]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := fan_err_rows_aux_size3 NStar Cg T hT k (by omega)
    calc T.N (k + 1) ^ (-(3 / 2 * (T.P (k + 1)).β)) * Real.sqrt (T.Aflat (k + 1)) ≤
          T.psi0 (k + 2) ^ 2 := h
      _ = 1 * T.psi0 (k + 1 + 1) ^ 2 := by ring_nf
      _ ≤ max 1 (max (v 1) (v 2)) * T.psi0 (k + 1 + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- The error rows of the fan for the layers that can afford the order: the time derivatives of the
deviations of the site gradients from their plane wave values and of the cross shears are bounded by
the fan sums times powers of `psi0` and `varpi`. -/
theorem fan_err_rows (NStar Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → NthrReg Pr Cg β ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n : ℕ) (hsites : LayersStructGauge Cg T n) :
    ∃ C : ℝ, ∀ i ≤ n + 1, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' ≤ k → n ≤ (T.P l').m0 →
      ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar → T.manStart (l' + 1) ≤ t' →
        ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
        ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
            C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i ∧
        |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi l' s‖⁻¹ • T.xi l' s)
              ((Reg.siteD T l' s) (perp (‖T.xi l' s‖⁻¹ • T.xi l' s)))) (Ici 0) t'| ≤
            C * T.psi0 (l' + 1) ^ 3 * T.varpiS l' * T.Ufan l' k i := by
  obtain ⟨hκ, -⟩ := hT.klog
  obtain ⟨K, hK1, hlay⟩ := hsites
  obtain ⟨Cs, hCs1, hsize⟩ := fan_err_rows_aux_size NStar Cg T hT
  have hFS := fan_sched NStar T hT.toCore
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨q, hq0, hq1, hlad⟩ := hFS.varpi_ladder
  have hϖ0 : 0 < T.varpiS 0 := (hFS.pos 0).2
  have hϖmono : ∀ m, T.varpiS 0 ≤ T.varpiS m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := hlad m
      nlinarith
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBC : C₁ ≤ B := le_max_right _ _
  set c₀ : ℝ := (max 1 (T.varpiS 0)⁻¹) ^ (n + 1) with hc₀def
  have hc₀1 : 1 ≤ c₀ := one_le_pow₀ (le_max_left _ _)
  set Cbig : ℝ := (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) * (16 * Cs * B) * Cs with hCbig
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h16 : 1 ≤ 16 * Cs * B := by nlinarith
  refine ⟨Cbig, fun i hi k hk m hm1 hmk hguard t' ht' htstar hman ↦ ?_⟩
  set β : ℝ := (T.P m).β with hβdef
  have hβ : 0 < β := (T.P m).β_pos
  have htI : t' ∈ T.I k := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨hAflat, _, hAlo, hAf4, hνΘ, hNp1, hNpg, hNe⟩ :=
    fan_err_rows_aux_dict NStar Cg T hT k m hm1 hmk t' htI
  set N : ℝ := T.N m with hNdef
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hlogN : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hAge1 : 1 ≤ T.Aflat m := fan_err_rows_aux_Aflat_ge NStar T hT.toCore m
  have hsqA1 : 1 ≤ Real.sqrt (T.Aflat m) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAge1
  have hX0 : 0 ≤ N ^ (-(13 / 8 * β)) := Real.rpow_nonneg hNpos.le _
  have hX32 : N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hX2 : N ^ (-(29 / 8 * β)) = N ^ (-(13 / 8 * β)) * N ^ (-(2 * β)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hX2le : N ^ (-(2 * β)) ≤ N ^ (-(3 / 2 * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  have hψpos : 0 < T.psi0 (m + 1) := (hFS.pos m).1
  have hϖpos : 0 < T.varpiS m := (hFS.pos m).2
  have hs1 := hsize m hm1
  rw [← hNdef, ← hβdef] at hs1
  have hN32ψ : N ^ (-(3 / 2 * β)) ≤ Cs * T.psi0 (m + 1) ^ 2 := by
    have h0 : 0 ≤ N ^ (-(3 / 2 * β)) := Real.rpow_nonneg hNpos.le _
    calc N ^ (-(3 / 2 * β)) = N ^ (-(3 / 2 * β)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(3 / 2 * β)) * Real.sqrt (T.Aflat m) := mul_le_mul_of_nonneg_left hsqA1 h0
      _ ≤ Cs * T.psi0 (m + 1) ^ 2 := hs1
  have hσ : T.sigmaFlat m = Real.sqrt κ * Real.sqrt (T.Aflat m) := by
    unfold TowerData.sigmaFlat; exact Real.sqrt_mul hκ.le _
  have hw : T.psi0 (m + 1) * T.sigmaFlat m ≤ B * T.varpiS m := by
    have h := (hC₁ m).1
    calc T.psi0 (m + 1) * T.sigmaFlat m = T.sigmaFlat m * T.psi0 (m + 1) := mul_comm _ _
      _ ≤ C₁ * T.varpiS m := h
      _ ≤ B * T.varpiS m := mul_le_mul_of_nonneg_right hBC hϖpos.le
  have hNνΘ : N ^ (-(3 / 2 * β)) * (T.nu m * |T.Theta m t'|) ≤
      16 * Cs * B * (T.psi0 (m + 1) * T.varpiS m) := by
    have h0 : 0 ≤ N ^ (-(3 / 2 * β)) := Real.rpow_nonneg hNpos.le _
    have hs2 : Real.sqrt 2 ≤ 2 := by norm_num
    calc N ^ (-(3 / 2 * β)) * (T.nu m * |T.Theta m t'|)
        ≤ N ^ (-(3 / 2 * β)) * (8 * Real.sqrt 2 * Real.sqrt κ * T.Aflat m) :=
          mul_le_mul_of_nonneg_left hνΘ h0
      _ = 8 * Real.sqrt 2 * (Real.sqrt κ * Real.sqrt (T.Aflat m)) *
          (N ^ (-(3 / 2 * β)) * Real.sqrt (T.Aflat m)) := by
          grind
      _ ≤ 8 * 2 * (Real.sqrt κ * Real.sqrt (T.Aflat m)) * (Cs * T.psi0 (m + 1) ^ 2) := by
          gcongr
      _ = 16 * Cs * T.psi0 (m + 1) * (T.psi0 (m + 1) * T.sigmaFlat m) := by rw [hσ]; ring
      _ ≤ 16 * Cs * T.psi0 (m + 1) * (B * T.varpiS m) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = 16 * Cs * B * (T.psi0 (m + 1) * T.varpiS m) := by ring
  obtain ⟨L, Ls, -, -, hLs, hrows⟩ := hlay m hm1
  have hSRk : T.StateRed k := (hT.state k hk).1
  have ht0 : 0 ≤ t' := by
    have h0k : T.t 0 < T.t k :=
      hSRk.t_mono (Set.mem_ofPred.mpr (Nat.zero_le k)) (Set.mem_ofPred.mpr (le_refl k)) hk
    rw [hSRk.t_zero] at h0k
    exact h0k.le.trans ht'.1
  have htI0 : t' ∈ Ico 0 T.Tstar := ⟨ht0, htstar⟩
  have hD := hrows.siteD hguard i hi t' htI0 hman
  have hG := hrows.siteG hguard i hi t' htI0 hman
  have hXr := hrows.cross hguard i hi t' htI0 hman
  set un : ℝ := Layer.Kreg n (T.P m).β * Real.log (T.N m) ^ EregS7 Pr Cg n (T.P m).β *
      T.N (m - 1) ^ 3 with hundef
  have hKreg0 : 0 ≤ Layer.Kreg n (T.P m).β := by unfold Layer.Kreg; positivity
  have hun0 : 0 ≤ un := by positivity
  obtain ⟨hroom, -⟩ := nthrReg_spec Pr Cg β N hβ ((hNreg β hβ).trans (hT.thresholds m hm1))
  have hroom' : un ^ (Tower.m0β β + 1) * N ^ (-(13 / 8 * β)) ≤ N ^ (-(3 / 2 * β)) :=
    hroom (T.N (m - 1)) hNp1 hNpg n hguard
  have hνΘpos : 0 < T.nu m * |T.Theta m t'| := by
    have hν : 0 < T.nu m := by
      unfold TowerData.nu; exact mul_pos (by rw [hNdef] at hNpos; exact hNpos)
          (Real.sqrt_pos.2 (div_pos hκ (by linarith)))
    have hΘ : 0 < |T.Theta m t'| := by
      have hA : 0 < T.Agrad m t' := by linarith
      unfold TowerData.Agrad at hA
      rcases (abs_nonneg (T.Theta m t')).eq_or_lt with h | h
      · rw [← h, zero_mul] at hA; exact absurd hA (lt_irrefl 0)
      · exact h
    exact mul_pos hν hΘ
  have hXpos : 0 < N ^ (-(13 / 8 * β)) := Real.rpow_pos_of_pos hNpos _
  have hLs0 : 0 ≤ Ls := by
    by_contra hneg
    push Not at hneg
    have h1 := hrows.siteD hguard 1 (by omega) t' htI0 hman
    rw [pow_one] at h1
    have : Ls * (T.N m ^ (-(13 / 8 * (T.P m).β)) * (T.nu m * |T.Theta m t'|)) < 0 :=
      mul_neg_of_neg_of_pos hneg (mul_pos hXpos hνΘpos)
    linarith [norm_nonneg (iteratedDerivWithin 1 (fun s ↦
        Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s)) (Ici 0) t')]
  set w : ℝ := T.psi0 (m + 1) * T.sigmaFlat m with hwdef
  have hw0 : 0 ≤ w := by rw [hwdef]; unfold TowerData.sigmaFlat; positivity
  have hLsle : Ls ≤ K * (un + w) := hLs
  have hLsi : Ls ^ i ≤ (2 * K) ^ i * (un ^ i + w ^ i) := by
    calc Ls ^ i ≤ (K * (un + w)) ^ i := pow_le_pow_left₀ hLs0 hLsle i
      _ = K ^ i * (un + w) ^ i := mul_pow _ _ _
      _ ≤ K ^ i * (2 ^ i * (un ^ i + w ^ i)) :=
          mul_le_mul_of_nonneg_left (fan_err_rows_aux_add_pow un w hun0 hw0 i)
            (pow_nonneg (by linarith) i)
      _ = (2 * K) ^ i * (un ^ i + w ^ i) := by rw [mul_pow]; ring
  have huni : un ^ i * N ^ (-(13 / 8 * β)) ≤ 2 * N ^ (-(3 / 2 * β)) := by
    have him : i ≤ Tower.m0β β + 1 := by
      have h' : n ≤ Tower.m0β β := hguard
      omega
    have h := fan_err_rows_aux_pow_le un hun0 i (Tower.m0β β) him
    calc un ^ i * N ^ (-(13 / 8 * β)) ≤ (1 + un ^ (Tower.m0β β + 1)) * N ^ (-(13 / 8 * β)) :=
          mul_le_mul_of_nonneg_right h hX0
      _ = N ^ (-(13 / 8 * β)) + un ^ (Tower.m0β β + 1) * N ^ (-(13 / 8 * β)) := by ring
      _ ≤ N ^ (-(3 / 2 * β)) + N ^ (-(3 / 2 * β)) := add_le_add hX32 hroom'
      _ = 2 * N ^ (-(3 / 2 * β)) := by ring
  have hwi : w ^ i ≤ B ^ i * T.varpiS m ^ i := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw0 hw i
  have hUi : T.varpiS m ^ i ≤ T.Ufan m k i := hFS.U_own m k i hmk
  have hU0 : 0 < T.Ufan m k i := hFS.U_pos m k i hmk
  have hc₀U : 1 ≤ c₀ * T.Ufan m k i := by
    have hϖm : T.varpiS 0 ≤ T.varpiS m := hϖmono m
    have h1 : 1 ≤ (max 1 (T.varpiS 0)⁻¹) * T.varpiS m := by
      calc (1 : ℝ) = (T.varpiS 0)⁻¹ * T.varpiS 0 := by field_simp
        _ ≤ (max 1 (T.varpiS 0)⁻¹) * T.varpiS m :=
            mul_le_mul (le_max_right _ _) hϖm hϖ0.le (le_trans zero_le_one (le_max_left _ _))
    have h2 : 1 ≤ ((max 1 (T.varpiS 0)⁻¹) * T.varpiS m) ^ i := one_le_pow₀ h1
    rw [mul_pow] at h2
    have h3 : (max 1 (T.varpiS 0)⁻¹) ^ i ≤ c₀ := by
      rw [hc₀def]; exact pow_le_pow_right₀ (le_max_left _ _) hi
    calc (1 : ℝ) ≤ (max 1 (T.varpiS 0)⁻¹) ^ i * T.varpiS m ^ i := h2
      _ ≤ c₀ * T.Ufan m k i := mul_le_mul h3 hUi (pow_nonneg hϖpos.le i) (by linarith)
  have h2Ki : (2 * K) ^ i ≤ (2 * K) ^ (n + 1) := pow_le_pow_right₀ h2K1 hi
  have hBi : B ^ i ≤ B ^ (n + 1) := pow_le_pow_right₀ hB1 hi
  have hcore : Ls ^ i * N ^ (-(13 / 8 * β)) ≤
      (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) * T.Ufan m k i * N ^ (-(3 / 2 * β)) := by
    have h32 : 0 ≤ N ^ (-(3 / 2 * β)) := Real.rpow_nonneg hNpos.le _
    have hA0 : 0 ≤ (2 * K) ^ i := pow_nonneg (by linarith) i
    calc Ls ^ i * N ^ (-(13 / 8 * β)) ≤ (2 * K) ^ i * (un ^ i + w ^ i) * N ^ (-(13 / 8 * β)) :=
          mul_le_mul_of_nonneg_right hLsi hX0
      _ = (2 * K) ^ i * (un ^ i * N ^ (-(13 / 8 * β)) + w ^ i * N ^ (-(13 / 8 * β))) := by ring
      _ ≤ (2 * K) ^ i * (2 * N ^ (-(3 / 2 * β)) + (B ^ i * T.varpiS m ^ i) * N ^ (-(3 / 2 * β))) :=
          mul_le_mul_of_nonneg_left (add_le_add huni (mul_le_mul hwi hX32 hX0 (by positivity))) hA0
      _ = (2 * K) ^ i * (2 * 1 + B ^ i * T.varpiS m ^ i) * N ^ (-(3 / 2 * β)) := by ring
      _ ≤ (2 * K) ^ (n + 1) * (2 * (c₀ * T.Ufan m k i) + B ^ (n + 1) * T.Ufan m k i) * N ^
          (-(3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_right _ h32
          apply mul_le_mul h2Ki _ (by positivity) (pow_nonneg (by linarith) _)
          have h2 : B ^ i * T.varpiS m ^ i ≤ B ^ (n + 1) * T.Ufan m k i :=
            mul_le_mul hBi hUi (pow_nonneg hϖpos.le i) (pow_nonneg (le_trans zero_le_one hB1) _)
          linarith
      _ = (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) * T.Ufan m k i * N ^ (-(3 / 2 * β)) := by ring
  set P : ℝ := (2 * K) ^ (n + 1) * (2 * c₀ + B ^ (n + 1)) with hPdef
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hPU0 : 0 ≤ P * T.Ufan m k i := mul_nonneg hP0 hU0.le
  refine ⟨?_, ?_, ?_⟩
  · calc ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s)) (Ici 0) t'‖
        ≤ Ls ^ i * (N ^ (-(13 / 8 * β)) * (T.nu m * |T.Theta m t'|)) := hD
      _ = (Ls ^ i * N ^ (-(13 / 8 * β))) * (T.nu m * |T.Theta m t'|) := by ring
      _ ≤ (P * T.Ufan m k i * N ^ (-(3 / 2 * β))) * (T.nu m * |T.Theta m t'|) :=
          mul_le_mul_of_nonneg_right hcore hνΘpos.le
      _ = P * T.Ufan m k i * (N ^ (-(3 / 2 * β)) * (T.nu m * |T.Theta m t'|)) := by ring
      _ ≤ P * T.Ufan m k i * (16 * Cs * B * (T.psi0 (m + 1) * T.varpiS m)) :=
        mul_le_mul_of_nonneg_left hNνΘ hPU0
      _ = (P * (16 * Cs * B) * 1) * T.psi0 (m + 1) * T.varpiS m * T.Ufan m k i := by ring
      _ ≤ (P * (16 * Cs * B) * Cs) * T.psi0 (m + 1) * T.varpiS m * T.Ufan m k i := by
          have hPc : P * (16 * Cs * B) * 1 ≤ P * (16 * Cs * B) * Cs :=
            mul_le_mul_of_nonneg_left hCs1 (by positivity)
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPc hψpos.le) hϖpos.le) hU0.le
      _ = Cbig * T.psi0 (m + 1) * T.varpiS m * T.Ufan m k i := by rw [hCbig, hPdef]
  · have hAg0 : 0 ≤ T.Agrad m t' := by linarith
    calc ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T m s - T.Theta m s • T.xi m s) (Ici 0) t'‖
        ≤ Ls ^ i * (N ^ (-(13 / 8 * β)) * T.Agrad m t') := hG
      _ = (Ls ^ i * N ^ (-(13 / 8 * β))) * T.Agrad m t' := by ring
      _ ≤ (P * T.Ufan m k i * N ^ (-(3 / 2 * β))) * T.Agrad m t' :=
        mul_le_mul_of_nonneg_right hcore hAg0
      _ ≤ (P * T.Ufan m k i * (Cs * T.psi0 (m + 1) ^ 2)) * T.Agrad m t' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN32ψ hPU0) hAg0
      _ = (P * 1 * Cs) * T.psi0 (m + 1) ^ 2 * T.Agrad m t' * T.Ufan m k i := by ring
      _ ≤ (P * (16 * Cs * B) * Cs) * T.psi0 (m + 1) ^ 2 * T.Agrad m t' * T.Ufan m k i := by
          have hPc : P * 1 * Cs ≤ P * (16 * Cs * B) * Cs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16 hP0) (by linarith)
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hPc (by positivity)) hAg0) hU0.le
      _ = Cbig * T.psi0 (m + 1) ^ 2 * T.Agrad m t' * T.Ufan m k i := by rw [hCbig, hPdef]
  · rw [hX2] at hXr
    calc |iteratedDerivWithin i
            (fun s ↦ inner ℝ (‖T.xi m s‖⁻¹ • T.xi m s)
              ((Reg.siteD T m s) (perp (‖T.xi m s‖⁻¹ • T.xi m s)))) (Ici 0) t'|
        ≤ Ls ^ i * (N ^ (-(13 / 8 * β)) * N ^ (-(2 * β)) * (T.nu m * |T.Theta m t'|)) := hXr
      _ = (Ls ^ i * N ^ (-(13 / 8 * β))) * (T.nu m * |T.Theta m t'|) * N ^ (-(2 * β)) := by ring
      _ ≤ (P * T.Ufan m k i * N ^ (-(3 / 2 * β))) * (T.nu m * |T.Theta m t'|) * N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcore hνΘpos.le)
            (Real.rpow_nonneg hNpos.le _)
      _ = P * T.Ufan m k i * (N ^ (-(3 / 2 * β)) * (T.nu m * |T.Theta m t'|)) * N ^
          (-(2 * β)) := by ring
      _ ≤ P * T.Ufan m k i * (16 * Cs * B * (T.psi0 (m + 1) * T.varpiS m)) *
          (Cs * T.psi0 (m + 1) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNνΘ hPU0) (hX2le.trans hN32ψ)
            (Real.rpow_nonneg hNpos.le _)
            (by positivity)
      _ = Cbig * T.psi0 (m + 1) ^ 3 * T.varpiS m * T.Ufan m k i := by rw [hCbig, hPdef]; ring

/-- The norm of a matrix is at most the sum of its entries in absolute value. -/
private theorem fan_err_exceptional_aux_opnorm (M : R2 →L[ℝ] R2) :
    ‖M‖ ≤ ∑ p : Fin 2, ∑ q : Fin 2, |inner ℝ (e p) (M (e q))| := by
  simp only [inner_e_left]
  exact M.norm_le_sum_norm_apply_single.trans
    ((Finset.sum_le_sum fun q _ ↦ PiLp.norm_le_sum_norm (M (e q))).trans_eq Finset.sum_comm)

/-- The derivatives of a matrix valued function are bounded by those of its entries. -/
theorem fan_err_exceptional_aux_normDeriv_clm {G : ℝ → (R2 →L[ℝ] R2)} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hG : ContDiffWithinAt ℝ n G s x) :
    ‖iteratedDerivWithin n G s x‖ ≤
      ∑ p : Fin 2, ∑ q : Fin 2,
        |iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (G t (e q))) s x| := by
  refine (fan_err_exceptional_aux_opnorm _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
  set L : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (innerSL ℝ (e p : R2)).comp ((ContinuousLinearMap.apply ℝ R2 (e q))) with hL
  have hfun : (fun t ↦ inner ℝ (e p) (G t (e q))) = fun t ↦ L (G t) := by rfl
  rw [hfun, Layer.timeRows_Xt_aux_clm L hG hs hx]
  simp [hL]

/-- The derivatives of a vector valued function are bounded by those of its coordinates. -/
theorem fan_err_exceptional_aux_normDeriv_vec {g : ℝ → R2} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hg : ContDiffWithinAt ℝ n g s x) :
    ‖iteratedDerivWithin n g s x‖ ≤ ∑ p : Fin 2,
      |iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (g t)) s x| := by
  have h : ∀ p : Fin 2, iteratedDerivWithin n (fun t ↦ inner ℝ (e p) (g t)) s x =
      inner ℝ (e p) (iteratedDerivWithin n g s x) := by
    intro p
    have hfun : (fun t ↦ inner ℝ (e p) (g t)) = fun t ↦ (innerSL ℝ (e p : R2)) (g t) := by rfl
    rw [hfun, Layer.timeRows_Xt_aux_clm _ hg hs hx]; simp
  rw [Fin.sum_univ_two, h 0, h 1, inner_e_left, inner_e_left]
  exact norm_le_abs_add_abs _

/-- Smoothness on `[a, b]` gives smoothness within `[0, ∞)` at interior points. -/
theorem fan_err_exceptional_aux_cdwa {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b x : ℝ}
    {n : ℕ∞} (hf : ContDiffOn ℝ n f (Icc a b)) (hax : a < x) (hxb : x < b) :
    ContDiffWithinAt ℝ n f (Ici 0) x := by
  have h1 : ContDiffWithinAt ℝ n f (Icc a b) x := hf x ⟨hax.le, hxb.le⟩
  have hmem : Icc a b ∈ nhdsWithin x (Ici 0) := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hax hxb)
  exact h1.mono_of_mem_nhdsWithin hmem

end SolutionConstruction
end BoussinesqBlowup
