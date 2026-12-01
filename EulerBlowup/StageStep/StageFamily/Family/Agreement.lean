/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.ReducedSystem.Prufer
import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.StepRecordsR.Suppliers.Scales
import EulerBlowup.StageStep.NextStage.CentreRows
import EulerBlowup.StageStep.NextStage.ChainPde.RowsAndStretching
import EulerBlowup.StageStep.NextStage.RunDressed.Manoeuvre
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.StageFamily.GainCeiling
public import EulerBlowup.StageStep.StageFamily.SeededWindow
import CAS.CEGA

/-!
# Admissibility and agreement of the stage runs

The next layer parameters are admissible for any gain `Λ ≥ 0.634 ρ_k^(1/2)`
(`hfam_of_Lr_aux_lam_adm_of_ge`). No crossing of a dressed run happens before slow time `8/5`
(`hfam_of_Lr_aux_noX85`), two partial runs with the same data up to the manoeuvre agree on its
start, amplitude and slow clock (`hfam_of_Lr_aux_agree85`), and a partial run agrees with the
reference run in the growth of layer `k + 1` up to slow time `8/5` (`hfam_of_Lr_aux_agreePartial`).
On a hold segment the drive is constant and the log growth rises by at most a small plateau
(`hfam_of_Lr_aux_holdLogGain`, `hfam_of_Lr_aux_plateauNum`), and the dressed pre-crossing run is
unique (`hfam_of_Lr_aux_preUnique`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

/-- Admissibility of the next layer parameters: the frequency of layer `k + 1` passes the threshold,
has `log N_{k+1} ≥ 2 log N_k`, `σ_k ≤ N_{k+1}^(β/4)`, `N_{k+1} ≥ e`, and the gain inequalities
relating `N_k`, `β` and `ρ_k` to `log N_{k+1}`. -/
theorem hfam_of_Lr_aux_lam_adm {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext
      (T.LamHi k) aPrev' t₁) :
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N) := by
  have hk : 1 ≤ k := hD.hk
  have hk0 : k ≠ 0 := by omega
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  obtain ⟨hA, hβ', -, -, -, -, hΛ', -⟩ := id hrun
  set P := T'.pl.P (k + 1)
  have hβpos : 0 < P.β := P.β_pos
  have hβle : P.β ≤ 1 / 80 := P.β_le
  obtain ⟨hβkpos, _, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
  have hββk : P.β ≤ (T.pl.P k).β := by
    rw [hβ']; rcases hD.beta with h | h
    · rw [h]
    · rw [h]; linarith only [hβkpos]
  have hm0 : (P.m0 : ℝ) ≤ 1 / (8 * P.β) := by
    have h1 : P.m0 ≤ Nat.floor (1 / (8 * P.β)) := by
      change Nat.floor (1 / (8 * P.β)) - 10 ≤ _; exact Nat.sub_le _ _
    calc (P.m0 : ℝ) ≤ (Nat.floor (1 / (8 * P.β)) : ℝ) := by exact_mod_cast h1
      _ ≤ 1 / (8 * P.β) := Nat.floor_le (by positivity)
  set D : ℝ := (P.m0 : ℝ) + P.β with hDdef
  have hD0 : 0 < D := by positivity
  have hβD : P.β * D ≤ 0.126 := by
    have h8 : P.β * (P.m0 : ℝ) ≤ 1 / 8 := by
      calc P.β * (P.m0 : ℝ) ≤ P.β * (1 / (8 * P.β)) := mul_le_mul_of_nonneg_left hm0 hβpos.le
        _ = 1 / 8 := by field_simp
    rw [hDdef, mul_add]; nlinarith only [h8, hβle, hβpos]
  have hNdef : P.N = Real.exp (T.LamHi k / D) := by
    rw [hDdef]; change Real.exp (P.Λ / ((P.m0 : ℝ) + P.β)) = _; rw [hΛ']
  have hNpos : 0 < P.N := by rw [hNdef]; exact Real.exp_pos _
  have hL : Real.log P.N = T.LamHi k / D := by rw [hNdef, Real.log_exp]
  set q : ℝ := P.β / D with hqdef
  have hqpos : 0 < q := by positivity
  have hqD : q * D = P.β := by rw [hqdef]; field_simp
  set r : ℝ := T.pl.rho k ^ (1 / 2 : ℝ) with hrdef
  have hqeq : SolutionConstruction.Escalation.qβ βnext = q := by
    rw [hqdef, hDdef, ← hβ']; rfl
  have hEa : (5 * (k : ℝ) + 1) * Real.log (T.pl.frakA k) + 4 * |Real.log κc| + 104 ≤ q * r := by
    have h := hD.esc.a; rw [hqeq] at h; exact h
  have hEb : Real.log (NStar βnext) ≤ 5.07 * βnext * r := hD.esc.b
  have hfr : ∀ i, i ≤ k → (1e5 : ℝ) ≤ T.pl.frakA i := sfR_adapt_aux_frakA_ge hSR hD.base hκ
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (Nat.sub_le _ _)
  set σ : ℝ := T.pl.sigmaFlat k with hσdef
  have hσnn : 0 ≤ σ := Real.sqrt_nonneg _
  have hρ : T.pl.rho k = T.pl.Aflat k / T.pl.Aflat (k - 1) := rfl
  have hρpos : 0 < T.pl.rho k := by rw [hρ]; positivity
  have hrpos : 0 < r := Real.rpow_pos_of_pos hρpos _
  have hrσ : r * Real.sqrt (κc * T.pl.Aflat (k - 1)) = σ := by
    rw [hrdef, ← Real.sqrt_eq_rpow, hσdef, Tower.TowerData.sigmaFlat, ← Real.sqrt_mul hρpos.le, hρ]
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff hAk1.ne']; ring
  have hσ1 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.Aflat (k - 1)) := by
    have h := hfr (k - 1) (by omega)
    unfold Tower.TowerData.frakA at h
    rw [show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith only [h])
  have hrle : 316 * r ≤ σ := by linarith only [mul_le_mul_of_nonneg_left hσ1 hrpos.le, hrσ]
  have hσpos : 0 < σ := by linarith only [hrle, hrpos]
  have h5k : (0 : ℝ) ≤ 5 * (k : ℝ) := by positivity
  have hlogA : 0 ≤ Real.log (T.pl.frakA k) := Real.log_nonneg (by linarith only [hfr k le_rfl])
  have h5klog : 0 ≤ 5 * (k : ℝ) * Real.log (T.pl.frakA k) := mul_nonneg h5k hlogA
  have habs : 0 ≤ |Real.log κc| := abs_nonneg _
  have hlogσ : Real.log σ = Real.log (T.pl.frakA k) / 2 := by
    rw [hσdef, Tower.TowerData.sigmaFlat, Real.log_sqrt (mul_pos hκ hAk).le, Tower.TowerData.frakA]
  have hψS := (schedule_sizes_ring _ T Cn k hD.state).2.1 (k + 1) (by omega) le_rfl
  have hψeq : T.pl.steerSched (k + 1) * (κc * T.pl.Aflat k) ^ (-(1 / 3 : ℝ)) =
      T.pl.psi0Sched (k + 1) := by
    rfl
  have hLam : 2318 * σ + 10 ≤ T.LamHi k := by
    unfold TowerData.LamHi
    rw [hψeq, ← hσdef]
    have h8 : (1159 : ℝ) ≤ 8 / T.pl.psi0Sched (k + 1) := by
      rw [le_div_iff₀ hψS.1]; linarith only [hψS.2]
    linarith only [mul_nonneg hσnn (sub_nonneg.2 h8), hσnn]
  have hq104 : 104 ≤ q * r := by linarith only [hEa, habs, h5klog, hlogA]
  have hNkpos : 0 < T.pl.N k := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hNβA : T.pl.N k ^ (T.pl.P k).β ≤ T.pl.Aflat k := by
    obtain ⟨-, h32, -⟩ := sfR_adapt_aux_Aflat_k _ hD.state
    have hψk := ((schedule_sizes_ring _ T Cn k hD.state).1 k hk le_rfl).2.1
    have hNβ : (T.pl.P k).thetaPark * T.pl.N k = T.pl.N k ^ (T.pl.P k).β := by
      have hN : T.pl.N k = (T.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right hk0]
      have hNp : 0 < (T.pl.P k).N := (T.pl.P k).N_pos
      rw [hN]; unfold LayerParams.thetaPark
      rw [show (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N =
          (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hNp]
      congr 1; ring
    have hx : 3.2 * T.pl.N k ^ (T.pl.P k).β ≤ T.pl.Aflat k * T.pl.psi0 k := by rw [← hNβ]; exact h32
    linarith only [hx, mul_le_mul_of_nonneg_left hψk hAk.le, hAk,
        Real.rpow_nonneg hNkpos.le (T.pl.P k).β]
  have hlnA : (T.pl.P k).β * Real.log (T.pl.N k) ≤ Real.log (T.pl.frakA k) + |Real.log κc| := by
    have h1 : (T.pl.P k).β * Real.log (T.pl.N k) ≤ Real.log (T.pl.Aflat k) := by
      rw [← Real.log_rpow hNkpos]; exact Real.log_le_log (Real.rpow_pos_of_pos hNkpos _) hNβA
    have h2 : Real.log (T.pl.Aflat k) = Real.log (T.pl.frakA k) - Real.log κc := by
      unfold Tower.TowerData.frakA; rw [Real.log_mul hκ.ne' hAk.ne']; ring
    have h3 := neg_abs_le (Real.log κc)
    linarith only [h1, h2, h3]
  have hlnNk : (T.pl.P k).β * Real.log (T.pl.N k) ≤ q * r := by
    linarith only [hlnA, hEa, habs, h5klog]
  have hσeq : T'.pl.sigmaFlat k = σ :=
    (Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hA.pl hSR.t_mono k le_rfl).2.2.2.1
  have h6 : 5.07 * P.β * r ≤ Real.log P.N := by
    rw [hL, le_div_iff₀ hD0]
    have h507 : (0 : ℝ) ≤ 5.07 * r := by positivity
    linarith only [mul_le_mul_of_nonneg_left hβD h507, hrle, hLam, hrpos, hσnn]
  refine ⟨?_, ?_, ?_, ?_, ?_, h6⟩
  · have h6' : Real.log (NStar βnext) ≤ Real.log P.N := by
      have : 5.07 * βnext * r ≤ Real.log P.N := by rw [← hβ']; exact h6
      exact hEb.trans this
    by_cases hN0 : 0 < NStar βnext
    · exact (Real.log_le_log_iff hN0 hNpos).1 h6'
    · linarith only [not_lt.1 hN0, hNpos]
  · rw [hL, le_div_iff₀ hD0]
    have hm : (T.pl.P k).β * (Real.log (T.pl.N k) * D) ≤ P.β * r := by
      calc (T.pl.P k).β * (Real.log (T.pl.N k) * D) =
            ((T.pl.P k).β * Real.log (T.pl.N k)) * D := by ring
        _ ≤ (q * r) * D := mul_le_mul_of_nonneg_right hlnNk hD0.le
        _ = P.β * r := by rw [mul_right_comm, hqD]
    refine le_of_mul_le_mul_left ?_ hβkpos
    linarith only [hm, mul_le_mul_of_nonneg_right hββk hrpos.le,
        mul_le_mul_of_nonneg_left hLam hβkpos.le,
      mul_le_mul_of_nonneg_left hrle hβkpos.le, hβkpos, mul_nonneg hβkpos.le hσnn,
        mul_nonneg hβkpos.le hrpos.le]
  · rw [hσeq, Real.rpow_def_of_pos hNpos, ← Real.exp_log hσpos, Real.exp_le_exp, hL]
    have h1 : Real.log σ ≤ q * r := by rw [hlogσ]; linarith only [hEa, hlogA, habs, h5klog]
    have hqr : q * r ≤ q * (T.LamHi k / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hrle, hLam, hσnn, hrpos]) hqpos.le
    calc Real.log σ ≤ q * (T.LamHi k / 4) := h1.trans hqr
      _ = T.LamHi k / D * (P.β / 4) := by rw [hqdef]; ring
  · rw [hNdef, Real.exp_le_exp, le_div_iff₀ hD0, one_mul]
    have h := mul_le_mul_of_nonneg_left hq104 hD0.le
    rw [show D * (q * r) = (q * D) * r by ring, hqD] at h
    linarith only [h, mul_le_mul_of_nonneg_right hβle hrpos.le, hrle, hLam, hσnn, hrpos]
  · set X : ℝ := Real.log P.N / (2 * P.β) with hXdef
    have hX : X = T.LamHi k / (2 * (P.β * D)) := by rw [hXdef, hL, div_div]; congr 1; ring
    have hX9 : 9000 * σ ≤ X := by
      rw [hX, le_div_iff₀ (by positivity)]
      have h18 : (0 : ℝ) ≤ 18000 * σ := by positivity
      linarith only [mul_le_mul_of_nonneg_left hβD h18, hLam, hσnn]
    have hXpos : 0 < X := by linarith only [hX9, hσpos]
    have he9 : Real.exp 9 ≤ 9000 := by cega
    have hlogX : 9 + Real.log (T.pl.frakA k) / 2 ≤ Real.log X := by
      have h1 : Real.log (9000 * σ) ≤ Real.log X := Real.log_le_log (by positivity) hX9
      rw [Real.log_mul (by norm_num) hσpos.ne', hlogσ] at h1
      have h2 : (9 : ℝ) ≤ Real.log 9000 := by rw [Real.le_log_iff_exp_le (by norm_num)]; exact he9
      linarith only [h1, h2]
    have hklog : |Real.log κc| ≤ 30 := hD.klog
    have hmain : (T.pl.P k).β * Real.log (T.pl.N k) ≤ 4 * Real.log X := by linarith
    have hdiv : Real.log (T.pl.N k) ≤ Real.log X * (4 / (T.pl.P k).β) := by
      rw [mul_div_assoc', le_div_iff₀ hβkpos]; linarith only [hmain]
    calc T.pl.N k = Real.exp (Real.log (T.pl.N k)) := (Real.exp_log hNkpos).symm
      _ ≤ Real.exp (Real.log X * (4 / (T.pl.P k).β)) := Real.exp_le_exp.2 hdiv
      _ = X ^ (4 / (T.pl.P k).β) := (Real.rpow_def_of_pos hXpos _).symm

/-- The same admissibility of the next layer parameters for any gain `Λ ≥ 0.634 ρ_k^(1/2)`. -/
theorem hfam_of_Lr_aux_lam_adm_of_ge {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (Λ : ℝ) (hΛ : 0.634 * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Λ)
    (aPrev' : ℝ) (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λ aPrev' t₁) :
    NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N) := by
  have hk : 1 ≤ k := hD.hk
  have hk0 : k ≠ 0 := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκ : 0 < κc := hD.kpos
  have hSR := hD.state.1
  obtain ⟨hA, hβ', -, -, -, -, hΛ', -⟩ := id hrun
  set P := T'.pl.P (k + 1)
  have hβpos : 0 < P.β := P.β_pos
  have hβle : P.β ≤ 1 / 80 := P.β_le
  obtain ⟨hβkpos, _, -⟩ := hSR.beta_dyadic k k hk le_rfl le_rfl
  have hββk : P.β ≤ (T.pl.P k).β := by
    rw [hβ']; rcases hD.beta with h | h
    · rw [h]
    · rw [h]; linarith only [hβkpos]
  have hx10 : (10 : ℝ) ≤ 1 / (8 * P.β) := by rw [le_div_iff₀ (by positivity)]; linarith only [hβle]
  have hfl : 10 ≤ Nat.floor (1 / (8 * P.β)) := Nat.le_floor (by exact_mod_cast hx10)
  have hm0 : (P.m0 : ℝ) ≤ 1 / (8 * P.β) - 10 := by
    have h1 : (P.m0 : ℝ) = (Nat.floor (1 / (8 * P.β)) : ℝ) - 10 := by
      change ((Nat.floor (1 / (8 * P.β)) - 10 : ℕ) : ℝ) = _; rw [Nat.cast_sub hfl]; norm_num
    rw [h1]; linarith only [Nat.floor_le (show (0 : ℝ) ≤ 1 / (8 * P.β) by positivity)]
  set D : ℝ := (P.m0 : ℝ) + P.β with hDdef
  have hD0 : 0 < D := by positivity
  have hβD : P.β * D ≤ 1 / 8 := by
    have h18 : P.β * (1 / (8 * P.β)) = 1 / 8 := by field_simp
    have h8 : P.β * (P.m0 : ℝ) ≤ 1 / 8 - 10 * P.β := by nlinarith
    rw [hDdef, mul_add]; nlinarith only [h8, hβle, hβpos]
  have hNdef : P.N = Real.exp (Λ / D) := by
    rw [hDdef]; change Real.exp (P.Λ / ((P.m0 : ℝ) + P.β)) = _; rw [hΛ']
  have hNpos : 0 < P.N := by rw [hNdef]; exact Real.exp_pos _
  have hL : Real.log P.N = Λ / D := by rw [hNdef, Real.log_exp]
  set q : ℝ := P.β / D with hqdef
  have hqpos : 0 < q := by positivity
  have hqD : q * D = P.β := by rw [hqdef]; field_simp
  set r : ℝ := T.pl.rho k ^ (1 / 2 : ℝ) with hrdef
  have hqeq : SolutionConstruction.Escalation.qβ βnext = q := by
    rw [hqdef, hDdef, ← hβ']; rfl
  have hEa : (5 * (k : ℝ) + 1) * Real.log (T.pl.frakA k) + 4 * |Real.log κc| + 104 ≤ q * r := by
    have h := hD.esc.a; rw [hqeq] at h; exact h
  have hEb : Real.log (NStar βnext) ≤ 5.07 * βnext * r := hD.esc.b
  have hfr : ∀ i, i ≤ k → (1e5 : ℝ) ≤ T.pl.frakA i := sfR_adapt_aux_frakA_ge hSR hD.base hκ
  have hAk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (Nat.sub_le _ _)
  have hfk1 : 0 < T.pl.frakA (k - 1) := by linarith only [hfr (k - 1) (Nat.sub_le _ _)]
  set σ : ℝ := T.pl.sigmaFlat k with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ hAk)
  have hρ : T.pl.rho k = T.pl.Aflat k / T.pl.Aflat (k - 1) := rfl
  have hρpos : 0 < T.pl.rho k := by rw [hρ]; positivity
  have hrpos : 0 < r := Real.rpow_pos_of_pos hρpos _
  have hΛpos : 0 < Λ := by linarith only [hΛ, hrpos]
  have h5k3 : (0 : ℝ) ≤ 5 * (k : ℝ) - 3 := by linarith only [hk1]
  have hlogA : 0 ≤ Real.log (T.pl.frakA k) := Real.log_nonneg (by linarith only [hfr k le_rfl])
  have habs : 0 ≤ |Real.log κc| := abs_nonneg _
  have hlogσ : Real.log σ = Real.log (T.pl.frakA k) / 2 := by
    rw [hσdef, Tower.TowerData.sigmaFlat, Real.log_sqrt (mul_pos hκ hAk).le, Tower.TowerData.frakA]
  have hq104 : 104 ≤ q * r := by linarith only [hEa, habs, mul_nonneg h5k3 hlogA, hlogA]
  have hNkpos : 0 < T.pl.N k := BoussinesqBlowup.TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hNβA : T.pl.N k ^ (T.pl.P k).β ≤ T.pl.Aflat k := by
    obtain ⟨-, h32, -⟩ := sfR_adapt_aux_Aflat_k _ hD.state
    have hψk := ((schedule_sizes_ring _ T Cn k hD.state).1 k hk le_rfl).2.1
    have hNβ : (T.pl.P k).thetaPark * T.pl.N k = T.pl.N k ^ (T.pl.P k).β := by
      have hN : T.pl.N k = (T.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right hk0]
      have hNp : 0 < (T.pl.P k).N := (T.pl.P k).N_pos
      rw [hN]; unfold LayerParams.thetaPark
      rw [show (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N =
          (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hNp]
      congr 1; ring
    have hx : 3.2 * T.pl.N k ^ (T.pl.P k).β ≤ T.pl.Aflat k * T.pl.psi0 k := by rw [← hNβ]; exact h32
    linarith only [hx, mul_le_mul_of_nonneg_left hψk hAk.le, hAk,
        Real.rpow_nonneg hNkpos.le (T.pl.P k).β]
  have hlnA : (T.pl.P k).β * Real.log (T.pl.N k) ≤ Real.log (T.pl.frakA k) + |Real.log κc| := by
    have h1 : (T.pl.P k).β * Real.log (T.pl.N k) ≤ Real.log (T.pl.Aflat k) := by
      rw [← Real.log_rpow hNkpos]; exact Real.log_le_log (Real.rpow_pos_of_pos hNkpos _) hNβA
    have h2 : Real.log (T.pl.Aflat k) = Real.log (T.pl.frakA k) - Real.log κc := by
      unfold Tower.TowerData.frakA; rw [Real.log_mul hκ.ne' hAk.ne']; ring
    have h3 := neg_abs_le (Real.log κc)
    linarith only [h1, h2, h3]
  have hlnNk4 : 4 * ((T.pl.P k).β * Real.log (T.pl.N k)) ≤ q * r := by
    linarith only [hlnA, hEa, habs, mul_nonneg h5k3 hlogA]
  have hρbig : (2.8e23 : ℝ) ≤ T.pl.rho k :=
    (schedule_sizes_ring _ T Cn k hD.state).2.2.2.2.2.2.2.2.2.1 k hk le_rfl
  have he1 := Real.exp_one_lt_d9
  have hlnρ : 50 ≤ Real.log (T.pl.rho k) := by
    rw [Real.le_log_iff_exp_le hρpos]
    have h2 : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le he1.le 50).trans (le_trans (by norm_num) hρbig)
  have hlnr : Real.log r = Real.log (T.pl.rho k) / 2 := by rw [hrdef, Real.log_rpow hρpos]; ring
  have hfrk : T.pl.frakA k = T.pl.frakA (k - 1) * T.pl.rho k := by
    unfold Tower.TowerData.frakA
    rw [hρ, mul_comm (κc * T.pl.Aflat (k - 1)), div_mul_eq_mul_div, eq_div_iff hAk1.ne']
    ring
  have hlnAk : Real.log (T.pl.frakA k) = Real.log (T.pl.frakA (k - 1)) + Real.log (T.pl.rho k) := by
    rw [hfrk, Real.log_mul hfk1.ne' hρpos.ne']
  have hprev : Real.log (T.pl.frakA (k - 1)) ≤ 0.4 * Real.log (T.pl.rho k) := by
    rcases Nat.lt_or_ge k 2 with hlt2 | hge2
    · have hfr0 : T.pl.frakA (k - 1) = 1e5 := by
        rw [show k - 1 = 0 by omega]; unfold Tower.TowerData.frakA
        rw [BoussinesqBlowup.TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl]
        exact hD.base.normalisation
      rw [hfr0]
      have h12 : Real.log 1e5 ≤ 12 := by cega
      linarith only [h12, hlnρ]
    · have hgap := hSR.S7_gap k hge2 le_rfl
      have ha1 : (1 : ℝ) ≤ T.pl.frakA (k - 1) := by linarith only [hfr (k - 1) (Nat.sub_le _ _)]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hge2
      have hpow : T.pl.frakA (k - 1) ^ (2.5 : ℝ) ≤ T.pl.rho k := by
        calc T.pl.frakA (k - 1) ^ (2.5 : ℝ) ≤ T.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
              Real.rpow_le_rpow_of_exponent_le ha1 (by nlinarith only [hk2])
          _ ≤ Real.exp 67 * T.pl.frakA (k - 1) ^ (2.5 + 3.17 * ((k : ℝ) - 2)) :=
              le_mul_of_one_le_left (Real.rpow_nonneg (by linarith only [ha1]) _)
                (Real.one_le_exp (by norm_num))
          _ ≤ T.pl.rho k := hgap
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hfk1 _) hpow
      rw [Real.log_rpow hfk1] at hlog
      linarith only [hlog]
  have hσeq : T'.pl.sigmaFlat k = σ :=
    (Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hA.pl hSR.t_mono k le_rfl).2.2.2.1
  have h6 : 5.07 * P.β * r ≤ Real.log P.N := by
    rw [hL, le_div_iff₀ hD0]
    have h507 : (0 : ℝ) ≤ 5.07 * r := by positivity
    linarith only [mul_le_mul_of_nonneg_left hβD h507, hΛ, hrpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, h6⟩
  · have h6' : Real.log (NStar βnext) ≤ Real.log P.N := by
      have : 5.07 * βnext * r ≤ Real.log P.N := by rw [← hβ']; exact h6
      exact hEb.trans this
    by_cases hN0 : 0 < NStar βnext
    · exact (Real.log_le_log_iff hN0 hNpos).1 h6'
    · linarith only [not_lt.1 hN0, hNpos]
  · rw [hL, le_div_iff₀ hD0]
    have hm : 4 * ((T.pl.P k).β * (Real.log (T.pl.N k) * D)) ≤ P.β * r := by
      calc 4 * ((T.pl.P k).β * (Real.log (T.pl.N k) * D)) =
            (4 * ((T.pl.P k).β * Real.log (T.pl.N k))) * D := by ring
        _ ≤ (q * r) * D := mul_le_mul_of_nonneg_right hlnNk4 hD0.le
        _ = P.β * r := by rw [mul_right_comm, hqD]
    refine le_of_mul_le_mul_left ?_ hβkpos
    linarith only [hm, mul_le_mul_of_nonneg_right hββk hrpos.le,
        mul_le_mul_of_nonneg_left hΛ hβkpos.le,
      mul_nonneg hβkpos.le hrpos.le]
  · rw [hσeq, Real.rpow_def_of_pos hNpos, ← Real.exp_log hσpos, Real.exp_le_exp, hL]
    have h5k5 : (0 : ℝ) ≤ 5 * (k : ℝ) - 5 := by linarith only [hk1]
    have h1 : 12 * Real.log σ ≤ q * r := by
      rw [hlogσ]; linarith only [hEa, hlogA, habs, mul_nonneg h5k5 hlogA]
    have hqr : q * r ≤ q * (3 * Λ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΛ, hrpos]) hqpos.le
    calc Real.log σ ≤ q * (3 * Λ) / 12 := by linarith only [h1, hqr]
      _ = Λ / D * (P.β / 4) := by rw [hqdef]; ring
  · rw [hNdef, Real.exp_le_exp, le_div_iff₀ hD0, one_mul]
    have h := mul_le_mul_of_nonneg_left hq104 hD0.le
    rw [show D * (q * r) = (q * D) * r by ring, hqD] at h
    linarith only [h, mul_le_mul_of_nonneg_right hβle hrpos.le, hΛ, hrpos]
  · set X : ℝ := Real.log P.N / (2 * P.β) with hXdef
    have hX : X = Λ / (2 * (P.β * D)) := by rw [hXdef, hL, div_div]; congr 1; ring
    have hX4 : 4 * Λ ≤ X := by
      rw [hX, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hβD (by positivity : (0 : ℝ) ≤ 8 * Λ), hΛpos]
    have hXr : r ≤ X := by linarith only [hX4, hΛ, hrpos]
    have hXpos : 0 < X := hrpos.trans_le hXr
    have hlogX : Real.log r ≤ Real.log X := Real.log_le_log hrpos hXr
    have hklog : |Real.log κc| ≤ 30 := hD.klog
    have hmain : (T.pl.P k).β * Real.log (T.pl.N k) ≤ 4 * Real.log X := by linarith
    have hdiv : Real.log (T.pl.N k) ≤ Real.log X * (4 / (T.pl.P k).β) := by
      rw [mul_div_assoc', le_div_iff₀ hβkpos]; linarith only [hmain]
    calc T.pl.N k = Real.exp (Real.log (T.pl.N k)) := (Real.exp_log hNkpos).symm
      _ ≤ Real.exp (Real.log X * (4 / (T.pl.P k).β)) := Real.exp_le_exp.2 hdiv
      _ = X ^ (4 / (T.pl.P k).β) := (Real.rpow_def_of_pos hXpos _).symm

/-- The growth of layer `k + 1` at the manoeuvre start is at most its value at slow time `8/5`. -/
theorem hfam_of_Lr_aux_growthMono85 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T T₁ : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (pn : LayerParams) (hSR : T.StateRed Cn k)
    (hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hp : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hrg : T₁.RunRegular k (T₁.pl.t (k + 1)))
    (hψ : 0 < T₁.pl.psi0 (k + 1)) (hψ8 : T₁.pl.psi0 (k + 1) ≤ 1 / 800) (hϖ : 0 < T₁.pl.varpiS k)
    (hΘ₀ : 0 < T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)))
    (hw : T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.manStart (k + 1)) / T₁.pl.growth (k + 1)
      (T₁.pl.manStart (k + 1)) ∈
      Icc (0 : ℝ) (3 / 2))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 (k + 1)) (flatControl s)
        (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl sv) (T₁.pl.childC k (T₁.pl.ofSlow k sv)) = 1 →
      T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) → 1 ≤ sv)
    (hdress : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T₁.pl.psi0 (k + 1)) d (fun s ↦
        T₁.pl.tauTilt k (T₁.pl.ofSlow k s) / T₁.pl.psi0 (k + 1))
        (T₁.pl.zOf k) 0 (T₁.pl.slow k (T₁.pl.t (k + 1))))
    (h85 : T₁.pl.ofSlow k (8 / 5) ≤ T₁.pl.t (k + 1)) :
    T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)) ≤
      T₁.pl.growth (k + 1) (T₁.pl.ofSlow k (8 / 5)) := by
  have hψ' : T₁.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdress
  have hms : T₁.pl.manStart (k + 1) ≤ T₁.pl.t (k + 1) := hsr.tD_gt.2.le
  have hψhalf : T₁.pl.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h1 | h2
    · exact hbig (by omega)
    · have hs := hsmall h2
      exact ⟨fun s ↦ (hs.eps1 s).trans (by norm_num), fun s ↦ (hs.eps2 s).trans (by norm_num),
        fun s ↦ (hs.eps3 s).trans (by norm_num), fun s ↦ (hs.lam s).trans (by norm_num), hs.eta⟩
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hslow_eq : ∀ u, T₁.pl.slow k u = T₁.pl.varpiS k * (u - T₁.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hslow_of : ∀ s, T₁.pl.slow k (T₁.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T₁.pl.manStart (k + 1) + s / T₁.pl.varpiS k - T₁.pl.manStart (k + 1) =
        s / T₁.pl.varpiS k by ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hslow_mono : ∀ a b', a ≤ b' → T₁.pl.slow k a ≤ T₁.pl.slow k b' := by
    intro a b' hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have h85s : (8 / 5 : ℝ) ≤ T₁.pl.slow k (T₁.pl.t (k + 1)) := by grind
  obtain ⟨sv, σv, _, -, hz0, -, hsolpre, hbefore, hpost, -⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T₁ k c pn.β pn.Λ pn.aPrev
      (T₁.pl.t (k + 1)) hSR hp hrg hϖ hψ hΘ₀ hsvc hψhalf
      (T₁.pl.t (k + 1)) ⟨hms, le_rfl⟩ d hd1 hsol
  have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
    unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
  set w := T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.manStart (k + 1)) / T₁.pl.growth (k + 1)
      (T₁.pl.manStart (k + 1)) with hwdef
  have hbox : IsBoxPoint (T₁.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1))) w :=
    ⟨⟨hψ, hψ', by rw [hX]; exact ⟨by norm_num, by norm_num⟩, hw,
      InBox.cell_of_le hψ hψ8 hX.le⟩, hΘ₀⟩
  have hTp : (8 / 5 : ℝ) ≤ min (T₁.pl.slow k (T₁.pl.t (k + 1))) sv := by
    rcases le_or_gt sv (T₁.pl.slow k (T₁.pl.t (k + 1))) with hle | hgt
    · obtain ⟨-, -, -, -, -, ⟨R, _, hRsv⟩, -⟩ := hpost hle
      have hcr := (hW.realizedBig.crossing _ _ _ _ hbox d hd1 hRB R).1
      rw [hRsv] at hcr
      exact le_min (by linarith [hcr.1]) (by linarith [hcr.1])
    · rw [min_eq_left hgt.le]; exact h85s
  have hz0' : T₁.pl.zOf k 0 = rsInit (T₁.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)))
      (w * T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1))) := by cas
  have hpre := preCross_theta_pos (T₁.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
      (T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1))) w
    (min (T₁.pl.slow k (T₁.pl.t (k + 1))) sv) hψ hψ' hΘ₀ hw.1 (by linarith) d heps (T₁.pl.zOf k)
      hz0' hsolpre.1 hsolpre.2
    (fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩)
  have h := (hpre (8 / 5) ⟨by norm_num, hTp⟩).1
  simpa [Tower.TowerData.zOf, St.Θ] using h

/-- No crossing happens before slow time `8/5`: every crossing `sv` of a dressed run before landing
has `sv ≥ 8/5`. -/
theorem hfam_of_Lr_aux_noX85 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn : ℝ → ℝ) (b : RingBaseParams g)
    (T T₁ : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (c : Tower.ControlMember Tower.flatScheme)
    (pn : LayerParams) (hSR : T.StateRed Cn k)
    (hsr : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ pn.aPrev)
    (hp : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₁ k c pn.β pn.Λ
      pn.aPrev (T₁.pl.t (k + 1)))
    (hrg : T₁.RunRegular k (T₁.pl.t (k + 1)))
    (hψ : 0 < T₁.pl.psi0 (k + 1)) (hψ8 : T₁.pl.psi0 (k + 1) ≤ 1 / 800) (hϖ : 0 < T₁.pl.varpiS k)
    (hΘ₀ : 0 < T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)))
    (hw : T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.manStart (k + 1)) / T₁.pl.growth (k + 1)
      (T₁.pl.manStart (k + 1)) ∈
      Icc (0 : ℝ) (3 / 2))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T₁.pl.psi0 (k + 1)) (flatControl s)
        (T₁.pl.childC k (T₁.pl.ofSlow k s)) < 1) →
      overTilt (T₁.pl.psi0 (k + 1)) (flatControl sv) (T₁.pl.childC k (T₁.pl.ofSlow k sv)) = 1 →
      T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) → 1 ≤ sv)
    (hdress : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T₁.pl.psi0 (k + 1)) d (fun s ↦
        T₁.pl.tauTilt k (T₁.pl.ofSlow k s) / T₁.pl.psi0 (k + 1))
        (T₁.pl.zOf k) 0 (T₁.pl.slow k (T₁.pl.t (k + 1)))) :
    ∀ sv : ℝ, Evolution.Crossed T₁ k sv → T₁.pl.ofSlow k sv ≤ T₁.pl.t (k + 1) →
    (8 / 5 : ℝ) ≤ sv := by
  have hψ' : T₁.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  intro sv' hcr hle
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdress
  have hms : T₁.pl.manStart (k + 1) ≤ T₁.pl.t (k + 1) := hsr.tD_gt.2.le
  have hψhalf : T₁.pl.psi0 (k + 1) ≤ 1 / 2 := by linarith
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h1 | h2
    · exact hbig (by omega)
    · have hs := hsmall h2
      exact ⟨fun s ↦ (hs.eps1 s).trans (by norm_num), fun s ↦ (hs.eps2 s).trans (by norm_num),
        fun s ↦ (hs.eps3 s).trans (by norm_num), fun s ↦ (hs.lam s).trans (by norm_num), hs.eta⟩
  have hslow_eq : ∀ u, T₁.pl.slow k u = T₁.pl.varpiS k * (u - T₁.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hslow_of : ∀ s, T₁.pl.slow k (T₁.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T₁.pl.manStart (k + 1) + s / T₁.pl.varpiS k - T₁.pl.manStart (k + 1) =
        s / T₁.pl.varpiS k by ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hslow_mono : ∀ a b', a ≤ b' → T₁.pl.slow k a ≤ T₁.pl.slow k b' := by
    intro a b' hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hsvS : sv' ≤ T₁.pl.slow k (T₁.pl.t (k + 1)) := by grind
  obtain ⟨sv, σv, _, -, -, -, -, -, hpost, hgt⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T₁ k c pn.β pn.Λ pn.aPrev
      (T₁.pl.t (k + 1)) hSR hp hrg hϖ hψ hΘ₀ hsvc hψhalf
      (T₁.pl.t (k + 1)) ⟨hms, le_rfl⟩ d hd1 hsol
  obtain ⟨hsv'pos, _, hat'⟩ := hcr
  rcases le_or_gt sv (T₁.pl.slow k (T₁.pl.t (k + 1))) with hcase | hcase
  · obtain ⟨_, -, -, -, -, ⟨R, -, hRsv⟩, -⟩ := hpost hcase
    have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
      unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
    have hbox : IsBoxPoint (T₁.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
        (T₁.pl.growth (k + 1) (T₁.pl.manStart (k + 1)))
        (T₁.pl.levelScale k * T₁.pl.whatD (k + 1) (T₁.pl.manStart (k + 1)) / T₁.pl.growth (k + 1)
          (T₁.pl.manStart (k + 1))) :=
      ⟨⟨hψ, hψ', by rw [hX]; exact ⟨by norm_num, by norm_num⟩, hw,
        InBox.cell_of_le hψ hψ8 hX.le⟩, hΘ₀⟩
    have hcert := (hW.realizedBig.crossing _ _ _ _ hbox d hd1 hRB R).1
    rw [hRsv] at hcert
    have hge : sv ≤ sv' := by grind
    linarith [hcert.1]
  · have := hgt hcase sv' ⟨hsv'pos.le, hsvS⟩
    linarith

/-- Two partial runs with the same data up to the manoeuvre agree on the manoeuvre start, amplitude,
slow rate, slow reparametrisation and the growth of layer `k + 1` up to the earlier end time. -/
theorem hfam_of_Lr_aux_agree85 {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) (K' : KOp)
    (T W' T₀ : TowerData g κc Pr) (k : ℕ) (c₁ c₂ : Tower.ControlMember Tower.flatScheme)
    (β Λ₁ Λ₂ a t₁ t₂ : ℝ)
    (htk : T.pl.t (k - 1) ≤ T.pl.t k)
    (h₁ : T.IsPartialRun pde K' W' k c₁ β Λ₁ a t₁) (h₂ : T.IsPartialRun pde K' T₀ k c₂ β Λ₂ a t₂)
    (hag : Evolution.RunsAgreeUpTo W' T₀ k (min t₁ t₂))
    (hms₁ : W'.pl.manStart (k + 1) ≤ t₁) (hms₂ : T₀.pl.manStart (k + 1) ≤ t₂) :
    W'.pl.manStart (k + 1) = T₀.pl.manStart (k + 1) ∧ W'.pl.frakAman k = T₀.pl.frakAman k ∧
      W'.pl.varpiS k = T₀.pl.varpiS k ∧ (∀ s, W'.pl.ofSlow k s = T₀.pl.ofSlow k s) ∧
      ∀ u ∈ Icc (T.pl.t k) (min t₁ t₂), W'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u := by
  set τ : ℝ := min t₁ t₂
  obtain ⟨⟨hψ, -, hkin, hman⟩, -, -⟩ := hag
  obtain ⟨hA₁, -, hst₁, _, hlt₁, -, -, haP₁, -⟩ := h₁
  obtain ⟨hA₂, -, hst₂, _, _, -, -, haP₂, -⟩ := h₂
  have hag₁ := hA₁.pl
  have hag₂ := hA₂.pl
  have hms_or : W'.pl.manStart (k + 1) ≤ τ ∨ T₀.pl.manStart (k + 1) ≤ τ := by grind
  have hms_eq : W'.pl.manStart (k + 1) = T₀.pl.manStart (k + 1) := hman hms_or
  have hmsτ : W'.pl.manStart (k + 1) ≤ τ := by grind
  have hbase : W'.pl.base = T₀.pl.base := hag₁.base.trans hag₂.base.symm
  have hP : ∀ m, m ≤ k → W'.pl.P m = T₀.pl.P m :=
    fun m hm ↦ (hag₁.params m hm).1.trans (hag₂.params m hm).1.symm
  have ht : ∀ m, m ≤ k → W'.pl.t m = T₀.pl.t m :=
    fun m hm ↦ (hag₁.times m hm).1.trans (hag₂.times m hm).1.symm
  have ht₁' : ∀ m, m ≤ k → W'.pl.t m = T.pl.t m := fun m hm ↦ (hag₁.times m hm).1
  have hN : ∀ m, m ≤ k → W'.pl.N m = T₀.pl.N m := by
    intro m hm; unfold Tower.TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have htIn : ∀ m, m ≤ k + 1 → W'.pl.tIn m = T₀.pl.tIn m := fun m hm ↦ ht (m - 1) (by omega)
  have htInT : ∀ m, m ≤ k + 1 → W'.pl.tIn m = T.pl.t (m - 1) := fun m hm ↦ ht₁' (m - 1) (by omega)
  have hX : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (W'.pl.tIn m) τ, W'.pl.X m u = T₀.pl.X m u :=
    fun m hm1 hm u hu ↦ funext ((hkin m hm1 hm u hu).1)
  have hRhat : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (W'.pl.tIn m) τ, ∀ s ∈ Icc (W'.pl.tIn m) τ,
      W'.pl.Rhat m u s = T₀.pl.Rhat m u s := fun m hm1 hm u hu s hs ↦
        ((hkin m hm1 hm u hu).2 s hs).2
  have hk_era : W'.pl.tIn k ≤ W'.pl.manStart (k + 1) := by grind
  have hmsI : W'.pl.manStart (k + 1) ∈ Icc (W'.pl.tIn k) τ := ⟨hk_era, hmsτ⟩
  have hxiN : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (W'.pl.tIn m) τ, W'.pl.xiN m u = T₀.pl.xiN m u := by
    intro m hm u hu
    unfold Tower.TowerData.xiN
    split_ifs with h0
    · rw [hψ u hu.2]
    · rw [hX m (by omega) hm u hu]
  have hgrowth : 1 ≤ k → ∀ u ∈ Icc (W'.pl.tIn k) τ, W'.pl.growth k u = T₀.pl.growth k u := by
    intro hk u hu
    unfold Tower.TowerData.growth
    rw [hRhat k hk (by omega) u hu (W'.pl.tIn k) ⟨le_rfl, hu.1.trans hu.2⟩, htIn k (by omega)]
  have hTheta : ∀ u ∈ Icc (W'.pl.tIn k) τ, W'.pl.Theta k u = T₀.pl.Theta k u := by
    intro u hu
    unfold Tower.TowerData.Theta
    split_ifs with h0
    · rw [hbase]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h0
      unfold Tower.TowerData.ramp
      rw [hgrowth hk u hu, hN (k - 1) (by omega), htIn k (by omega), hP k le_rfl]
  have hAgrad : ∀ u ∈ Icc (W'.pl.tIn k) τ, W'.pl.Agrad k u = T₀.pl.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta u hu, hN k le_rfl, hxiN k (by omega) u hu]
  have hψ0 : W'.pl.psi0 (k + 1) = T₀.pl.psi0 (k + 1) := by
    change (W'.pl.P (k + 1)).psi0 = (T₀.pl.P (k + 1)).psi0
    unfold LayerParams.psi0; rw [hst₁, hst₂, haP₁, haP₂]
  have hfrak : W'.pl.frakAman k = T₀.pl.frakAman k := by
    unfold Tower.TowerData.frakAman; rw [hAgrad _ hmsI, hms_eq]
  have hϖ : W'.pl.varpiS k = T₀.pl.varpiS k := by
    unfold Tower.TowerData.varpiS; rw [hψ0, hAgrad _ hmsI, hms_eq]
  have hof : ∀ s, W'.pl.ofSlow k s = T₀.pl.ofSlow k s := fun s ↦ by
    unfold Tower.TowerData.ofSlow; rw [hms_eq, hϖ]
  refine ⟨hms_eq, hfrak, hϖ, hof, fun u hu ↦ ?_⟩
  have htIn1 : W'.pl.tIn (k + 1) = T.pl.t k := by grind
  have huI : u ∈ Icc (W'.pl.tIn (k + 1)) τ := ⟨by rw [htIn1]; exact hu.1, hu.2⟩
  unfold Tower.TowerData.growth
  rw [hRhat (k + 1) (by omega) le_rfl u huI (W'.pl.tIn (k + 1)) ⟨le_rfl, huI.1.trans huI.2⟩,
      htIn (k + 1) le_rfl]

/-- A run whose manoeuvre starts by `t₁` starts it at the window time `tW`, and its units `aPrev`
equal its manoeuvre amplitude `𝔞_man`. -/
theorem hfam_of_Lr_aux_amanX {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ)
    (Kc : ThrConsts)
    (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
    (pn : LayerParams) (hpns : pn.steer = T.pl.steerSched (k + 1)) (Λ₂ : ℝ)
    (c₀ : Tower.ControlMember Tower.flatScheme) (W : TowerData g κc Pr) (tW : ℝ)
    (hW : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ pn.β pn.Λ pn.aPrev tW)
    (hBW : W.BaseOKRing Cn b) (hregW : W.RunRegular k tW)
    (hmsW : W.pl.manStart (k + 1) = tW)
    (hrecW : ∀ s ∈ Ico (T.pl.t k) tW, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En
      T W k s ∧ StageCarried Cn T W k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(W.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (haW : pn.aPrev = W.pl.frakAman k)
    (Γ : Evolution.StepConsts k)
    (hSFc : ∀ t₀ : ℝ, T.pl.t k < t₀ → t₀ ≤ tW →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K W k c₀ pn.β pn.Λ pn.aPrev t₀ →
      W.BaseOKRing Cn b → W.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv W.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W k
        s ∧ StageCarried Cn T W k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(W.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore W k c₀ t₀ → Evolution.StepFactsCore K χ₀ hχ T W b k pn c₀ t₀ Γ)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ₂ pn.aPrev t₁)
    (hB : T'.BaseOKRing Cn b) (hreg : T'.RunRegular k t₁)
    (hpn₂ : T'.pl.P (k + 1) = { pn with Λ := Λ₂ })
    (hrec : ∀ s ∈ Ico (T.pl.t k) (T'.pl.manStart (k + 1)), s ≤ t₁ →
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s, |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc))
    (hSFf : ∀ t₀ : ℝ, T.pl.t k < t₀ → t₀ ≤ t₁ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ₂ pn.aPrev t₀ →
      T'.BaseOKRing Cn b → T'.RunRegular k t₀ →
      (∀ v ∈ Icc 0 t₀, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t₀, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t₀ → ∀ t ∈ Icc (T.pl.t k) t₀, |(T'.nbg (k + 1) t₀).kappaC t| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t₀ → t₀ ≤ T'.pl.ofSlow k (8 / 5) →
      Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₀ Γ)
    (hms : T'.pl.manStart (k + 1) ≤ t₁) :
    T'.pl.manStart (k + 1) = tW ∧ pn.aPrev = T'.pl.frakAman k := by
  have hSR := hD.state.1
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have h01 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; simp [hSR.t_zero]
  have hmanle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k :=
    (stepFactsR_suppliers_aux_pins hSR).2.2
  have hMW : (W.pl.P (k + 1)).M = pn.M := by rw [sfR_book_aux_pn_eq _ K T W k c₀ pn tW hW hpns]
  have hMT : (T'.pl.P (k + 1)).M = pn.M := by rw [hpn₂]; rfl
  refine aman_of_window_of_agree K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD pn Λ₂
      c₀ W tW hW hmsW
    hrecW haW c T' t₁ hrun hrec hms (fun hsteer hNL τ hkτ hτW hτ' ↦ ?_)
  rcases hkτ.eq_or_lt with heq | hlt
  · rw [← heq]; exact Evolution.members_agree_aux_prefixAgree K hK χ₀ hχ η T W T' b k pn c₀ c tW t₁
        hW hrun hMW hMT
  have hWτ := Tower.isPartialRun_restrict K hK χ₀ hχ η T W b k c₀ tW τ hW hmonoOn h01 ⟨hkτ, hτW.le⟩
    (aman_of_window_aux_diffAt hW τ (by linarith) hτW)
  have hTτ := Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c t₁ τ hrun hmonoOn h01
      ⟨hkτ, hτ'.le.trans hms⟩
    (aman_of_window_aux_diffAt hrun τ (by linarith) (lt_of_lt_of_le hτ' hms))
  have hregWτ : W.RunRegular k τ := hregW.mono hτW.le
  have hregTτ : T'.RunRegular k τ := hreg.mono (hτ'.le.trans hms)
  have hrecWτ : ∀ s ∈ Icc (T.pl.t k) τ,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T W k s ∧
      StageCarried Cn T W k s :=
    fun s hs ↦ ⟨(hrecW s ⟨hs.1, lt_of_le_of_lt hs.2 hτW⟩).1,
      (hrecW s ⟨hs.1, lt_of_le_of_lt hs.2 hτW⟩).2.1⟩
  have hrecTτ : ∀ s ∈ Icc (T.pl.t k) τ,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s :=
    fun s hs ↦ ⟨(hrec s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩ (hs.2.trans (hτ'.le.trans hms))).1,
      (hrec s ⟨hs.1, lt_of_le_of_lt hs.2 hτ'⟩ (hs.2.trans (hτ'.le.trans hms))).2.1⟩
  have hψW : ∀ v ∈ Icc 0 τ, |deriv W.pl.ψ v| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T W k hW.1.pl.control hSR (fun s hs ↦ (hrecWτ s hs).2.1)
  have hψT : ∀ v ∈ Icc 0 τ, |deriv T'.pl.ψ v| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T T' k hrun.1.pl.control hSR
      (fun s hs ↦ (hrecTτ s hs).2.1)
  have hΓW := hSFc τ hlt hτW.le hWτ hBW hregWτ hψW hrecWτ (hrecW τ ⟨hkτ, hτW⟩).2.2
      (hNL c₀ W pn.Λ τ hWτ (by rw [hmsW]; exact hτW.le))
  have hΓT := hSFf τ hlt (hτ'.le.trans hms) hTτ hB hregTτ hψT hrecTτ
      (hrec τ ⟨hkτ, hτ'⟩ (hτ'.le.trans hms)).2.2
    (hNL c T' Λ₂ τ hTτ hτ'.le) (by
      have hϖ := stageSystemR_window_aux_varpiS_nonneg T T' k c _ _ _ _ hrun hsteer
      unfold Tower.TowerData.ofSlow; have :=
        div_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) hϖ; linarith)
  have hcapT : min τ τ ≤ T'.pl.ofSlow k (8 / 5) := by
    have hϖ := stageSystemR_window_aux_varpiS_nonneg T T' k c _ _ _ _ hrun hsteer
    rw [min_self]
    unfold Tower.TowerData.ofSlow
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) hϖ
    linarith
  have hnoX : ∀ sv : ℝ, Evolution.Crossed W k sv → min τ τ ≤ W.pl.ofSlow k sv := by
    intro sv hsv
    have hϖ := stageSystemR_window_aux_varpiS_nonneg T W k c₀ _ _ _ _ hW hsteer
    rw [min_self]; unfold Tower.TowerData.ofSlow; have :=
      div_nonneg hsv.1.le hϖ; rw [hmsW]; linarith
  have h := Evolution.preCrossing_indep_upTo Cn K hK χ₀ hχ η T W T' b hηb k hSR.t_mono hmanle
      pn Λ₂ c₀ c τ τ Γ
    hWτ hBW hΓW hTτ hB hpn₂ hΓT hcapT hnoX
  rwa [min_self] at h

/-- A partial run agrees with the reference run `T₀` in the growth of layer `k + 1` up to
`min(τ₀, w, ofSlow(8/5))`, and once `w` passes `τ₀` or `ofSlow(8/5)` the two runs share the time of
slow clock `8/5`, the manoeuvre start and the slow rate. -/
theorem hfam_of_Lr_aux_agreePartial {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cn Cr Cε En : ℝ → ℝ)
    (b : RingBaseParams g)
    (T : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (hκ : 0 < κc) (hSR : T.StateRed Cn k)
    (hηb : ∀ s ≥ 0, b.η s = η (s / g.R₀))
    (pn : LayerParams) (Λs : ℝ) (Γ : Evolution.StepConsts k)
    (c₀ : Tower.ControlMember Tower.flatScheme) (T₀ : TowerData g κc Pr) (τ₀ : ℝ)
    (hτ₀ : τ₀ = T₀.pl.ofSlow k (8 / 5))
    (hp₀ : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T₀ k c₀ pn.β pn.Λ pn.aPrev τ₀)
    (hB₀ : T₀.BaseOKRing Cn b)
    (hCore₀ : Evolution.StepFactsCore K χ₀ hχ T T₀ b k pn c₀ τ₀ Γ)
    (hms₀ : T₀.pl.manStart (k + 1) ≤ τ₀)
    (hτ₀k : T.pl.t k < τ₀)
    (hnoX₀ : ∀ sv : ℝ, Evolution.Crossed T₀ k sv → τ₀ ≤ T₀.pl.ofSlow k sv)
    (c : Tower.ControlMember Tower.flatScheme)
    (hFrame : ∀ (T' : TowerData g κc Pr) (t : ℝ), T.pl.t k < t → t ≤ τ₀ →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λs pn.aPrev t →
      T'.BaseOKRing Cn b → T'.RunRegular k t →
      (∀ v ∈ Icc 0 t, |deriv T'.pl.ψ v| ≤ 1) →
      (∀ s ∈ Icc (T.pl.t k) t, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
        s ∧ StageCarried Cn T T' k s) →
      (T.pl.t k < t → ∀ t' ∈ Icc (T.pl.t k) t, |(T'.nbg (k + 1) t).kappaC t'| ≤ 2 * κc) →
      Evolution.NotLandedBefore T' k c t → t ≤ T'.pl.ofSlow k (8 / 5) →
      Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t Γ)
    (T' : TowerData g κc Pr) (t₁ w : ℝ)
    (hrunw : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λs pn.aPrev w)
    (hBT : T'.BaseOKRing Cn b)
    (hregw : T'.RunRegular k w) (htkw : T.pl.t k < w) (hpn₂ : T'.pl.P (k + 1) = { pn with Λ := Λs })
    (hrec : ∀ s ∈ Icc (T.pl.t k) w, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T
      T' k s ∧ StageCarried Cn T T' k s)
    (hκC : ∀ t ∈ Icc (T.pl.t k) w, |(T'.nbg (k + 1) w).kappaC t| ≤ 2 * κc)
    (hpos : ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u)
    (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hϖ : T'.pl.manStart (k + 1) ≤ w → 0 < T'.pl.varpiS k)
    (hdm : T'.pl.manStart (k + 1) ≤ w → DressedManoeuvreRing T' k w t₁)
    (hratio : T'.pl.manStart (k + 1) ≤ w →
      0.63 ≤ T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
        T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∧
        T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) / T'.pl.growth (k + 1)
          (T'.pl.manStart (k + 1)) ≤ 3 / 2) :
    (∀ u ∈ Icc (T.pl.t k) (min τ₀ (min w (T'.pl.ofSlow k (8 / 5)))), T'.pl.growth (k + 1) u =
      T₀.pl.growth (k + 1) u) ∧
    ((τ₀ ≤ w ∨ T'.pl.ofSlow k (8 / 5) ≤ w) →
      T'.pl.ofSlow k (8 / 5) = τ₀ ∧ T'.pl.manStart (k + 1) = T₀.pl.manStart (k + 1) ∧
      T'.pl.varpiS k = T₀.pl.varpiS k) := by
  have hψ₀' : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  have hmonoOn : MonotoneOn T.pl.t {i | i ≤ k} := hSR.t_mono.monotoneOn
  have htkm : T.pl.t (k - 1) ≤ T.pl.t k := hmonoOn (by simp) (by simp) (Nat.sub_le k 1)
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have h01 : 0 ≤ T.pl.tIn 1 := by unfold Tower.TowerData.tIn; simp [hSR.t_zero]
  have hmanle : ∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k :=
    (stepFactsR_suppliers_aux_pins hSR).2.2
  have hsteer : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  set ms := T'.pl.manStart (k + 1) with hms_def
  set τ' : ℝ := T'.pl.ofSlow k (8 / 5) with hτ'
  set w'' : ℝ := min τ₀ (min w τ')
  have hϖ0 : 0 ≤ T'.pl.varpiS k :=
    stageSystemR_window_aux_varpiS_nonneg T T' k c _ _ _ _ hrunw hsteer
  have hmsτ' : ms ≤ τ' := by
    rw [hτ']
    unfold Tower.TowerData.ofSlow
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5) hϖ0
    rw [hms_def]
    linarith
  have htkms : T.pl.t k < ms := hrunw.2.2.2.2.1
  have hw''w : w'' ≤ w := (min_le_right _ _).trans (min_le_left _ _)
  have hw''τ' : w'' ≤ τ' := (min_le_right _ _).trans (min_le_right _ _)
  have hw''τ₀ : w'' ≤ τ₀ := min_le_left _ _
  have hkw'' : T.pl.t k < w'' := lt_min hτ₀k (lt_min htkw (htkms.trans_le hmsτ'))
  have hrun'' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λs
      pn.aPrev w'' := by
    rcases eq_or_lt_of_le hw''w with h | h
    · rw [h]; exact hrunw
    · exact Tower.isPartialRun_restrict K hK χ₀ hχ η T T' b k c w w'' hrunw hmonoOn h01
          ⟨hkw''.le, hw''w⟩
        (aman_of_window_aux_diffAt hrunw w'' (ht0.trans_lt hkw'') h)
  have hreg'' : T'.RunRegular k w'' := hregw.mono hw''w
  have hrec'' : ∀ s ∈ Icc (T.pl.t k) w'',
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s := fun s hs ↦ hrec s ⟨hs.1, hs.2.trans hw''w⟩
  have hψ1'' : ∀ v ∈ Icc 0 w'', |deriv T'.pl.ψ v| ≤ 1 :=
    mu_L1_small_parked_ring_aux_psidot Cn T T' k hrunw.1.pl.control hSR
      (fun s hs ↦ (hrec'' s hs).2.1)
  have htIn' : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel]; exact (hrunw.1.pl.times k le_rfl).1
  have hκC'' : T.pl.t k < w'' → ∀ t ∈ Icc (T.pl.t k) w'',
      |(T'.nbg (k + 1) w'').kappaC t| ≤ 2 * κc := by
    intro _ t ht
    have h1 := (manR_laws_aux_kread T' (k + 1) w'' t (by rw [htIn']; exact ht.1) ht.2).1
    have h2 := (manR_laws_aux_kread T' (k + 1) w t (by rw [htIn']; exact ht.1) (ht.2.trans hw''w)).1
    rw [h1, ← h2]; exact hκC t ⟨ht.1, ht.2.trans hw''w⟩
  have hofmono : ∀ a b', a ≤ b' → T'.pl.ofSlow k a ≤ T'.pl.ofSlow k b' := fun a b' h ↦ by
    unfold Tower.TowerData.ofSlow; have := div_le_div_of_nonneg_right h hϖ0; linarith
  have hNL'' : Evolution.NotLandedBefore T' k c w'' := by
    intro sv hcr
    rcases le_or_gt w'' (T'.pl.ofSlow k sv) with hge | hlt
    · exact hge.trans (hofmono _ _ (by linarith [c.pos]))
    · have hof_ge : ms ≤ T'.pl.ofSlow k sv := by
        unfold Tower.TowerData.ofSlow; have := div_nonneg hcr.1.le hϖ0; rw [hms_def]; linarith
      have hmsw'' : ms ≤ w'' := hof_ge.trans hlt.le
      have hmsw : ms ≤ w := hmsw''.trans hw''w
      have hϖp : 0 < T'.pl.varpiS k := hϖ hmsw
      have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
        intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
      have hslow_of : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
        intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
        rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
            s / T'.pl.varpiS k by rw [hms_def]; ring, mul_div_cancel₀ _ hϖp.ne']
      have hslow_mono : ∀ a b', a ≤ b' → T'.pl.slow k a ≤ T'.pl.slow k b' := by
        intro a b' hab
        rw [hslow_eq, hslow_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) hϖp.le
      have hlev : ∀ t' ∈ Icc (T.pl.t k) w,
          inner ℝ (perp (T'.pl.xiN (k + 1) t')) (T'.pl.xiN k t') ≠ 0 :=
        fun t' ht' ↦ (Tower.stepFacts_suppliers_aux_sd_level (hrec t' ht').1.2.1).ne'
      have hψ2 : T'.pl.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      have hsvc : ∀ sv' : ℝ, 0 < sv' →
          (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s)
            (T'.pl.childC k (T'.pl.ofSlow k s)) < 1) →
          overTilt (T'.pl.psi0 (k + 1)) (flatControl sv')
            (T'.pl.childC k (T'.pl.ofSlow k sv')) = 1 →
          T'.pl.ofSlow k sv' ≤ w'' → 1 ≤ sv' := by
        intro sv' h0 hb h1 _
        have hcr' : Evolution.Crossed T' k sv' := ⟨h0, hb, h1⟩
        have he : sv' = sv := Evolution.crossed_unique T' k hcr' hcr
        rw [he]
        exact Evolution.sv_ge_one K hK χ₀ hχ η T T' b k hk c { pn with Λ := Λs } w sv hrunw htkm ht0
            hψ₀ hψ2 hϖp hcr
          (hlt.trans_le hw''w) hlev
      obtain ⟨d, hd1, hbig, hsmall, hsol, -⟩ := (hdm hmsw).2.2.2.2.2.2.2.2.2.1
      have hsol'' : ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
          T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
          (T'.pl.zOf k) 0 (T'.pl.slow k w'') :=
        ⟨hsol.1.mono (Icc_subset_Icc_right (hslow_mono _ _ hw''w)),
          fun s hs ↦ hsol.2 s ⟨hs.1, lt_of_lt_of_le hs.2 (hslow_mono _ _ hw''w)⟩⟩
      have hΘ₀ : 0 < T'.pl.growth (k + 1) ms := hpos ms ⟨htkms.le, hmsw⟩
      have hw32 : T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
          T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∈
          Icc (0 : ℝ) (3 / 2) := ⟨by linarith [(hratio hmsw).1], (hratio hmsw).2⟩
      have hψhalf : T'.pl.psi0 (k + 1) ≤ 1 / 2 := by linarith
      obtain ⟨svd, σv, hsvd, -, -, -, -, -, hpost, hgt⟩ :=
        theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c pn.β Λs pn.aPrev w'' hSR
          hrun'' hreg'' hϖp hψ₀ hΘ₀ hsvc hψhalf
          w'' ⟨hmsw'', le_rfl⟩ d hd1 hsol''
      have hsvS : sv < T'.pl.slow k w'' := by
        have := hslow_mono _ _ hlt.le; rw [hslow_of] at this
        rcases this.lt_or_eq with h | h
        · exact h
        · exfalso
          have hos : T'.pl.ofSlow k (T'.pl.slow k w'') = w'' := by
            rw [hslow_eq]
            unfold Tower.TowerData.ofSlow
            rw [mul_div_cancel_left₀ _ hϖp.ne', hms_def]
            ring
          rw [h, hos] at hlt; exact lt_irrefl _ hlt
      rcases le_or_gt svd (T'.pl.slow k w'') with hcase | hcase
      · obtain ⟨hbelow, hat, -, -, -, ⟨R, -, hRsv⟩, -⟩ := hpost hcase
        have hRB : d.InRealizedBigBox := by
          rcases Nat.lt_or_ge k 2 with h1 | h2
          · exact hbig (by omega)
          · have hs := hsmall h2
            exact ⟨fun s ↦ (hs.eps1 s).trans (by norm_num), fun s ↦ (hs.eps2 s).trans (by norm_num),
              fun s ↦ (hs.eps3 s).trans (by norm_num), fun s ↦
                (hs.lam s).trans (by norm_num), hs.eta⟩
        have hX : Tower.TowerData.entryXOf (k + 1) = 1 := by
          unfold Tower.TowerData.entryXOf; rw [ite_eq_right (by omega)]
        have hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) (Tower.TowerData.entryXOf (k + 1))
            (T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)))
            (T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
              T'.pl.growth (k + 1) (T'.pl.manStart (k + 1))) :=
          ⟨⟨hψ₀, hψ₀', by rw [hX]; exact ⟨by norm_num, by norm_num⟩, hw32,
            InBox.cell_of_le hψ₀ hψ8 hX.le⟩, hΘ₀⟩
        have hcert := (hW.realizedBig.crossing _ _ _ _ hbox d hd1 hRB R).1
        rw [hRsv] at hcert
        have he : sv = svd := Evolution.crossed_unique T' k hcr ⟨hsvd, hbelow, hat⟩
        have h85 : (8 / 5 : ℝ) ≤ sv + c.D := by rw [he]; linarith [hcert.1, c.pos]
        exact hw''τ'.trans (by rw [hτ']; exact hofmono _ _ h85)
      · exfalso
        have := hgt hcase sv ⟨hcr.1.le, hsvS.le⟩
        linarith [hcr.2.2]
  have hΓT := hFrame T' w'' hkw'' hw''τ₀ hrun'' hBT hreg'' hψ1'' hrec'' hκC'' hNL'' hw''τ'
  have hnoXmin : ∀ sv : ℝ, Evolution.Crossed T₀ k sv → min τ₀ w'' ≤ T₀.pl.ofSlow k sv :=
    fun sv hsv ↦ (min_le_left _ _).trans (hnoX₀ sv hsv)
  have hag := Evolution.preCrossing_indep_upTo Cn K hK χ₀ hχ η T T₀ T' b hηb k hSR.t_mono hmanle pn
      Λs c₀ c τ₀ w'' Γ
    hp₀ hB₀ hCore₀ hrun'' hBT hpn₂ hΓT ((min_le_right _ _).trans hw''τ') hnoXmin
  have hmin : min τ₀ w'' = w'' := min_eq_right hw''τ₀
  rw [hmin] at hag
  have hag' := hag
  obtain ⟨⟨-, -, hkin, hman⟩, -, -⟩ := hag'
  have htIn₀ : T₀.pl.tIn (k + 1) = T.pl.t k := by
    change T₀.pl.t (k + 1 - 1) = _; rw [Nat.add_sub_cancel]; exact (hp₀.1.pl.times k le_rfl).1
  have hgr : ∀ u ∈ Icc (T.pl.t k) w'', T'.pl.growth (k + 1) u = T₀.pl.growth (k + 1) u := by
    intro u hu
    have huI : u ∈ Icc (T₀.pl.tIn (k + 1)) w'' := ⟨by rw [htIn₀]; exact hu.1, hu.2⟩
    have h :=
      ((hkin (k + 1) (by omega) le_rfl u huI).2 (T₀.pl.tIn (k + 1)) ⟨le_rfl, huI.1.trans huI.2⟩).2
    unfold Tower.TowerData.growth
    rw [htIn', ← htIn₀, h]
  refine ⟨hgr, fun hreach ↦ ?_⟩
  have hcases : T₀.pl.manStart (k + 1) ≤ w'' ∨ T'.pl.manStart (k + 1) ≤ w'' := by
    rcases le_total τ' τ₀ with hle | hle
    · right
      have hτ'w : τ' ≤ w := hreach.elim (fun h ↦ hle.trans h) id
      exact le_min (hmsτ'.trans hle) (le_min (hmsτ'.trans hτ'w) hmsτ')
    · left
      have hτ₀w : τ₀ ≤ w := hreach.elim id (fun h ↦ hle.trans h)
      exact le_min hms₀ (le_min (hms₀.trans hτ₀w) (hms₀.trans hle))
  have hmsw'' : ms ≤ w'' := by grind
  have hag0 : Evolution.RunsAgreeUpTo T₀ T' k (min τ₀ w'') := by rw [hmin]; exact hag
  obtain ⟨hmsE, -, hϖE, hofE, -⟩ :=
    hfam_of_Lr_aux_agree85 _ K T T₀ T' k c₀ c pn.β pn.Λ Λs pn.aPrev τ₀ w'' htkm hp₀ hrun'' hag0
    hms₀ hmsw''
  refine ⟨?_, hmsE.symm, hϖE.symm⟩
  rw [hτ', hτ₀]; exact (hofE (8 / 5)).symm

/-- On a hold segment with `C ≥ C₀` and `Θ > 0` the drive `V` is constant and `log Θ` rises by at
most `(1 + ε)/C₀² · max(V/Θ, 0) · (s - a)`. -/
private theorem hfam_of_Lr_aux_holdLogGain (ψ₀ : ℝ) (hψ : 0 < ψ₀)
    (d : ReducedSystem.Dressing) (p : ℝ → ℝ)
    (x : ℝ → St) (a b : ℝ)
    (hsol : ReducedSystem.SolvesDressedRs ψ₀ d p x a b) (εb : ℝ) (hεb : εb < 1)
    (hε : ∀ s ∈ Ioo a b, |d.ε₂ s| ≤ εb)
    (hq : ∀ s ∈ Ioo a b, BoussinesqBlowup.torque ψ₀ (p s) (x s).C = 0)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (hC : ∀ s ∈ Icc a b, C₀ ≤ (x s).C) (hΘ : ∀ s ∈ Icc a b, 0 < (x s).Θ) :
    (∀ s ∈ Icc a b, (x s).V = (x a).V) ∧
    ∀ s ∈ Icc a b, Real.log (x s).Θ ≤ Real.log (x a).Θ + (1 + εb) / C₀ ^ 2 * max ((x a).V / (x a).Θ)
      0 * (s - a) := by
  obtain ⟨hcont, hder⟩ := hsol
  have hm : ∀ s, 0 < feedDen ψ₀ (x s).C := fun s ↦ by unfold feedDen; positivity
  have hΘd : ∀ s ∈ Ioo a b,
      HasDerivAt (fun s ↦ (x s).Θ) ((1 + d.ε₂ s) * ((x s).V / feedDen ψ₀ (x s).C)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 2
    simpa [ReducedSystem.dressedRsField, St.Θ] using this
  have hVd : ∀ s ∈ Ioo a b,
      HasDerivAt (fun s ↦ (x s).V)
      ((1 + d.ε₃ s) * (BoussinesqBlowup.torque ψ₀ (p s) (x s).C * (x s).Θ)) s := by
    intro s hs
    have := (hasDerivAt_pi.1 (hder s hs)) 3
    simpa [ReducedSystem.dressedRsField, St.V] using this
  have hΘc : ContinuousOn (fun s ↦ (x s).Θ) (Icc a b) :=
    (continuous_apply 2).comp_continuousOn hcont
  have hVc : ContinuousOn (fun s ↦ (x s).V) (Icc a b) :=
    (continuous_apply 3).comp_continuousOn hcont
  have hVd0 : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ (x s).V) 0 s := fun s hs ↦ by grind
  have hVm : MonotoneOn (fun s ↦ (x s).V) (Icc a b) :=
    ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hVc hVd0 fun _ _ ↦ le_rfl
  have hVa : MonotoneOn (fun s ↦ -(x s).V) (Icc a b) :=
    ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hVc.neg (fun s hs ↦ by
      have h := (hVd0 s hs).neg; rw [neg_zero] at h; exact h) fun _ _ ↦ le_rfl
  have hVconst : ∀ s ∈ Icc a b, (x s).V = (x a).V := fun s hs ↦ by
    have h1 := hVm (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
    have h2 := hVa (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
    simp only at h1 h2; linarith
  refine ⟨hVconst, ?_⟩
  set K : ℝ := (1 + εb) / C₀ ^ 2 * max ((x a).V / (x a).Θ) 0 with hK
  have h2 : ∀ s ∈ Ioo a b, 0 ≤ 1 + d.ε₂ s ∧ 1 + d.ε₂ s ≤ 1 + εb := fun s hs ↦ by grind
  rcases lt_or_ge b a with hba | hab
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.2 hba)
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hΘa := hΘ a haI
  have hΘge : 0 ≤ (x a).V → ∀ s ∈ Icc a b, (x a).Θ ≤ (x s).Θ := fun hV s hs ↦
    (ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hΘc hΘd fun t ht ↦
      mul_nonneg (h2 t ht).1 (div_nonneg
        (by rw [hVconst t (Ioo_subset_Icc_self ht)]; exact hV) (hm t).le)) haI hs hs.1
  have hslope : ∀ s ∈ Ioo a b, (1 + d.ε₂ s) * ((x s).V / feedDen ψ₀ (x s).C) / (x s).Θ ≤ K := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hΘs := hΘ s hsI
    rw [hVconst s hsI]
    rcases le_or_gt (x a).V 0 with hV0 | hVpos
    · have : (1 + d.ε₂ s) * ((x a).V / feedDen ψ₀ (x s).C) / (x s).Θ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (h2 s hs).1
            (div_nonpos_of_nonpos_of_nonneg hV0 (hm s).le)) hΘs.le
      exact this.trans
          (by rw [hK]; exact mul_nonneg
               (div_nonneg (by linarith [(h2 s hs).1, (h2 s hs).2]) (sq_nonneg _))
               (le_max_right _ _))
    · have hra : (x a).V / (x a).Θ = max ((x a).V / (x a).Θ) 0 :=
        (max_eq_left (div_nonneg hVpos.le hΘa.le)).symm
      have hfd : C₀ ^ 2 ≤ feedDen ψ₀ (x s).C := by
        unfold feedDen; nlinarith [hC s hsI, sq_nonneg ψ₀, hC₀]
      have hΘas := hΘge hVpos.le s hsI
      calc (1 + d.ε₂ s) * ((x a).V / feedDen ψ₀ (x s).C) / (x s).Θ
          = (1 + d.ε₂ s) * (x a).V / (feedDen ψ₀ (x s).C * (x s).Θ) := by
            rw [← mul_div_assoc, div_div]
        _ ≤ (1 + εb) * (x a).V / (C₀ ^ 2 * (x a).Θ) := by
            apply div_le_div₀ (mul_nonneg (by linarith [(h2 s hs).1, (h2 s hs).2]) hVpos.le)
              (mul_le_mul_of_nonneg_right (h2 s hs).2 hVpos.le) (mul_pos (pow_pos hC₀ 2) hΘa)
              (mul_le_mul hfd hΘas hΘa.le (hm s).le)
        _ = K := by rw [hK, ← hra, div_mul_div_comm]
  have hgd : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ -(Real.log (x s).Θ - K * (s - a)))
      (-((1 + d.ε₂ s) * ((x s).V / feedDen ψ₀ (x s).C) / (x s).Θ - K)) s := fun s hs ↦
    (((hΘd s hs).log (hΘ s (Ioo_subset_Icc_self hs)).ne').sub
      ((hasDerivAt_id s).sub_const a |>.const_mul K |>.congr_deriv (by ring))).neg
  have hgc : ContinuousOn (fun s ↦ -(Real.log (x s).Θ - K * (s - a))) (Icc a b) :=
    ((hΘc.log fun s hs ↦ (hΘ s hs).ne').sub (by fun_prop)).neg
  have hgm : MonotoneOn (fun s ↦ -(Real.log (x s).Θ - K * (s - a))) (Icc a b) :=
    ReducedSystem.monotoneOn_of_hasDerivAt_nonneg hgc hgd fun s hs ↦ by linarith [hslope s hs]
  intro s hs
  have := hgm haI hs hs.1
  simp only [sub_self, mul_zero, sub_zero] at this
  linarith

/-- After the excursion of the realized control the torque of the reduced run vanishes. -/
private theorem hfam_of_Lr_aux_holdTorqueAlong {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : Tower.TowerData g κc Pr) (k : ℕ) (sv σv D S : ℝ)
    (hψ : T'.pl.psi0 (k + 1) ≠ 0) (hD : 0 ≤ D)
    (hctl : ∀ s ∈ Icc 0 S, T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1) =
      ReducedSystem.flatRealizedControl (T'.pl.psi0 (k + 1)) σv D sv (fun s' ↦
        T'.pl.childC k (T'.pl.ofSlow k s')) s)
    (hC : ∀ s ∈ Ioc (sv + D) S, T'.pl.childC k (T'.pl.ofSlow k s) ≠ 0) (hsv : 0 ≤ sv) :
    ∀ s ∈ Ioo (sv + D) S, BoussinesqBlowup.torque (T'.pl.psi0 (k + 1))
      (T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1))
      (T'.pl.zOf k s).C = 0 := by
  intro s hs
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hzC : (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := by
    simp [Tower.TowerData.zOf, St.C]
  rw [hctl s ⟨hs0, hs.2.le⟩, hzC]
  unfold ReducedSystem.flatRealizedControl
  rw [ite_eq_right (by linarith [hs.1]), ite_eq_right (by linarith [hs.1])]
  exact ReducedSystem.holdTrajectory_exists_torque_aux hψ (hC s ⟨hs.1, hs.2.le⟩)

/-- Numerical plateau bound: with `C₀ ≥ 0.9999` and the drive ratio small, the hold gain
`(1 + 0.0015)/C₀² · max(V/Θ, 0) · L` is at most `1/20`. -/
private theorem hfam_of_Lr_aux_plateauNum (C₀ V Θ Vs Θs L : ℝ) (hC₀ : 0.9999 ≤ C₀) (hΘs : 0 < Θs)
    (hVle : V ≤ Vs)
    (hΘge : (1 - 0.43) * Θs ≤ Θ) (h1 : Vs / Θs ≤ 0.2981) (hL0 : 0 ≤ L) (hL : L ≤ 1 / 20) :
    (1 + 0.0015) / C₀ ^ 2 * max (V / Θ) 0 * L ≤ 1 / 20 := by
  have hΘ : 0 < Θ := by linarith
  have h1' : Vs ≤ 0.2981 * Θs := (div_le_iff₀ hΘs).1 h1
  have hr : max (V / Θ) 0 ≤ 0.523 := by
    refine max_le ?_ (by norm_num)
    rw [div_le_iff₀ hΘ]; linarith
  have hC2 : 0.9998 ≤ C₀ ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hC₀ 2)
  have hK : (1 + 0.0015) / C₀ ^ 2 ≤ 1.0015 / 0.9998 :=
    div_le_div₀ (by norm_num) (by norm_num) (by norm_num) hC2
  calc (1 + 0.0015) / C₀ ^ 2 * max (V / Θ) 0 * L ≤ (1.0015 / 0.9998 * 0.523) * (1 / 20) :=
        mul_le_mul (mul_le_mul hK hr (le_max_right _ _) (by norm_num)) hL hL0 (by norm_num)
    _ ≤ 1 / 20 := by norm_num

/-- Uniqueness of the dressed pre-crossing run for a dressing in the realized big box. -/
theorem hfam_of_Lr_aux_preUnique (ψ₀ : ℝ) (hψ : 0 < ψ₀) (d : ReducedSystem.Dressing)
    (hRB : d.InRealizedBigBox)
    (x y : ℝ → St) (T : ℝ)
    (hx : ReducedSystem.SolvesDressedRs ψ₀ d flatControl x 0 T)
    (hy : ReducedSystem.SolvesDressedRs ψ₀ d flatControl y 0 T) (h0 : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨hxc, hxd⟩ := hx
  obtain ⟨hyc, hyd⟩ := hy
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hyc
  set M := |Bx| + |By| with hM
  have hM0 : 0 ≤ M := by positivity
  refine BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t z ↦
      ReducedSystem.dressedRsField ψ₀ d t (flatControl t) z) (s := fun _ ↦ {z : St | ‖z‖ ≤ M})
    (fun t _ ↦ ReducedSystem.flat_preCrossingRun_exists_lip_aux (d := d)
      (t := t) hψ hM0 (hRB.eps2 t) (hRB.eps3 t) (hRB.lam t))
    hxc hyc hxd hyd (fun t ht ↦ ?_) (fun t ht ↦ ?_) h0
  · change ‖x t‖ ≤ M
    exact (hBx t (Ioo_subset_Icc_self ht)).trans
        ((le_abs_self _).trans (by rw [hM]; linarith [abs_nonneg By]))
  · change ‖y t‖ ≤ M
    exact (hBy t (Ioo_subset_Icc_self ht)).trans
        ((le_abs_self _).trans (by rw [hM]; linarith [abs_nonneg Bx]))

/-- Up to a time `w`, the reduced run of layer `k + 1` is either a dressed pre-crossing run that has
not crossed yet, or a flat manoeuvre of length `c.D` past slow time `8/5` after whose end the log
growth rises by at most `1/20`. -/
theorem hfam_of_Lr_aux_capG_prologue {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (hW : LandingWindowsW)
    (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cn : ℝ → ℝ) (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (hcD : c.D ≤ if k = 1 then rbD2 else rsD2)
    (βnext Λnext aPrevNext w : ℝ) (hSR : T.StateRed Cn k)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext w)
    (hreg : T'.RunRegular k w)
    (hms : T'.pl.manStart (k + 1) ≤ w)
    (hϖ : 0 < T'.pl.varpiS k) (hψ₀ : 0 < T'.pl.psi0 (k + 1)) (hψ8 : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (hU4 : T'.pl.slow k w ≤ 4)
    (hpos : ∀ u ∈ Icc (T.pl.t k) w, 0 < T'.pl.growth (k + 1) u)
    (hdress : ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 (k + 1)) d (fun s ↦
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / T'.pl.psi0 (k + 1)) (T'.pl.zOf k) 0 (T'.pl.slow k w))
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) w,
      (∃ s' ∈ Icc 0 (T'.pl.slow k u),
        BoussinesqBlowup.overTilt (T'.pl.psi0 (k + 1)) (flatControl s')
        (T'.pl.childC k (T'.pl.ofSlow k s')) = 1) →
      T'.pl.psi0 (k + 1) / Real.tan (T'.pl.psi0 (k + 1)) ≤ T'.pl.childC k u)
    (hratio : T'.pl.levelScale k * T'.pl.whatD (k + 1) (T'.pl.manStart (k + 1)) /
      T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ∈ Icc (0 : ℝ) (3 / 2))
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k w ≤ sv + c.D + 1 / 20)
    (h85 : T'.pl.ofSlow k (8 / 5) ≤ w) :
    ∃ (c₀ Θ₀ wb : ℝ) (_ : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb) (d : ReducedSystem.Dressing)
        (_ : d.IsC1) (_ : k = 1 → d.InRealizedBigBox) (_ : 2 ≤ k → d.InRealizedSmallBox),
        (∃ R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb flatControl d,
            (∀ s ∈ Icc 0 (T'.pl.slow k w), R.x s = T'.pl.zOf k s) ∧ T'.pl.slow k w ≤ R.sv ∧
            (∀ s ∈ Icc 0 (T'.pl.slow k w), 0 < (R.x s).Θ)) ∨
        (∃ M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) c₀ Θ₀ wb d, M.D =
          c.D ∧ 8 / 5 ≤ M.SD ∧
            (∀ s ∈ Icc 0 (min (T'.pl.slow k w) M.SD), M.traj s = T'.pl.zOf k s) ∧
            (∀ s ∈ Icc 0 (min (T'.pl.slow k w) M.SD), 0 < (M.traj s).Θ) ∧
            (M.SD ≤ T'.pl.slow k w → ∀ s ∈ Icc M.SD (T'.pl.slow k w),
              Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
                Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k M.SD)) + 1 / 20)) := by
  have hψ100 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hψ8.trans (by norm_num)
  set ψ₀ := T'.pl.psi0 (k + 1) with hψdef
  set ms := T'.pl.manStart (k + 1) with hmsdef
  set S := T'.pl.slow k w with hSdef
  set c₀ : ℝ := Tower.TowerData.entryXOf (k + 1) with hc₀
  set Θ₀ : ℝ := T'.pl.growth (k + 1) ms with hΘ₀def
  set wb : ℝ := T'.pl.levelScale k * T'.pl.whatD (k + 1) ms / T'.pl.growth (k + 1) ms with hwbdef
  have htkms : T.pl.t k ≤ ms := (hrun.2.2.2.2.1).le
  have ht0 : 0 ≤ T.pl.t k := sfR_book_aux_t_nonneg hSR k le_rfl
  have hΘ₀ : 0 < Θ₀ := hpos _ ⟨htkms, hms⟩
  have hX01 : c₀ ∈ Icc (0 : ℝ) 1 := by
    rw [hc₀]; unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hbox : IsBoxPoint ψ₀ c₀ Θ₀ wb :=
    ⟨⟨hψ₀, hψ100, hX01, hratio, InBox.cell_of_le hψ₀ hψ8 hX01.2⟩, hΘ₀⟩
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdress
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have hcD' : c.D ≤ rbD2 := by
    by_cases h1 : k = 1
    · rw [ite_eq_left h1] at hcD; exact hcD
    · rw [ite_eq_right h1] at hcD; exact hcD.trans (by unfold rsD2 rbD2; norm_num)
  have hslow_eq : ∀ v, T'.pl.slow k v = T'.pl.varpiS k * (v - ms) := by
    intro v; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hslow_of : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hmsdef]; ring, mul_div_cancel₀ _ hϖ.ne']
  have hof_slow : ∀ v, T'.pl.ofSlow k (T'.pl.slow k v) = v := by grind
  have hof_mono : ∀ a' b', a' ≤ b' → T'.pl.ofSlow k a' ≤ T'.pl.ofSlow k b' := by
    intro a' b' hab
    unfold Tower.TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖ.le
    linarith
  have hof0 : T'.pl.ofSlow k 0 = ms := by unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hS85 : 8 / 5 ≤ S := by
    have := mul_le_mul_of_nonneg_left (show T'.pl.ofSlow k (8 / 5) - ms ≤ w - ms by linarith) hϖ.le
    rw [← hslow_eq, ← hslow_eq, hslow_of] at this; exact this
  have hS0 : 0 ≤ S := by linarith
  have hofI : ∀ s ∈ Icc 0 S, T'.pl.ofSlow k s ∈ Icc ms w := fun s hs ↦
    ⟨by rw [← hof0]; exact hof_mono _ _ hs.1, by rw [← hof_slow w]; exact hof_mono _ _ hs.2⟩
  have hzC : ∀ s, (T'.pl.zOf k s).C = T'.pl.childC k (T'.pl.ofSlow k s) := fun s ↦ by
    simp [Tower.TowerData.zOf, St.C]
  have hzΘpos : ∀ s ∈ Icc 0 S, 0 < (T'.pl.zOf k s).Θ := fun s hs ↦ by
    rw [growth_tail_ring_aux_zOf]; exact hpos _ ⟨htkms.trans (hofI s hs).1, (hofI s hs).2⟩
  have hsvc := manR_dressed_s_tr_2_aux_svc (K := K) (hK := hK) (χ₀ := χ₀) (hχ := hχ) (η := η)
      (b := b) (T := T) (k := k) (Cn := Cn)
    (βnext := βnext) (Λnext := Λnext) (aPrevNext := aPrevNext) (c := c) (T' := T')
      (t₁ := w) hk hSR hrun hreg hϖ hψ₀ hψ100 hΘ₀ hU4
    d hd1 hbig hsmall hsol
  obtain ⟨sv, σv, hsv0, hctl, hz0, _, hsolpre, hbefore, hpost, hnox⟩ :=
    theoremHR_runDressed_aux_preCrossing K hK χ₀ hχ η Cn b T T' k c βnext Λnext aPrevNext w hSR hrun
      hreg hϖ hψ₀ hΘ₀ hsvc (by linarith) w
      ⟨hms, le_rfl⟩ d hd1 hsol
  refine ⟨c₀, Θ₀, wb, hbox, d, hd1, hbig, hsmall, ?_⟩
  have hGne : T'.pl.growth (k + 1) ms ≠ 0 := by rw [← hΘ₀def]; exact hΘ₀.ne'
  have hwbΘ : wb * Θ₀ = T'.pl.levelScale k * T'.pl.whatD (k + 1) ms := by grind
  rcases lt_or_ge S sv with hSsv | hsvS
  · left
    obtain ⟨R, hR1, -⟩ := ReducedSystem.flat_preCrossingRun_exists_dressed ψ₀ c₀ Θ₀ wb
        hbox.1 hΘ₀ d hd1
      (fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩) hRB.lam (fun s ↦
        (hRB.eta s).trans (by norm_num))
    have hmin : min S sv = S := min_eq_left hSsv.le
    rw [hmin] at hsolpre
    have hinit : T'.pl.zOf k 0 = R.x 0 := by rw [R.init, hz0, hwbΘ]
    have huniq : ∀ T₁, T₁ ≤ S → T₁ ≤ R.sv → EqOn (T'.pl.zOf k) R.x (Icc 0 T₁) := fun T₁ h1 h2 ↦
      hfam_of_Lr_aux_preUnique ψ₀ hψ₀ d hRB _ _ T₁
        ⟨hsolpre.1.mono (Icc_subset_Icc le_rfl h1), fun s hs ↦ hsolpre.2 s ⟨hs.1, hs.2.trans_le h1⟩⟩
        ⟨R.solves.1.mono (Icc_subset_Icc le_rfl h2), fun s hs ↦
          R.solves.2 s ⟨hs.1, hs.2.trans_le h2⟩⟩ hinit
    have hSle : S ≤ R.sv := by
      by_contra hlt
      push Not at hlt
      have heq := huniq R.sv hlt.le le_rfl ⟨R.sv_pos.le, le_rfl⟩
      have h1 := R.crossing
      rw [← heq, hzC] at h1
      have h2 := hnox hSsv R.sv ⟨R.sv_pos.le, hlt.le⟩
      linarith
    have heqS := huniq S le_rfl hSle
    refine ⟨R, fun s hs ↦ (heqS hs).symm, hSle, fun s hs ↦ ?_⟩
    rw [← heqS hs]; exact hzΘpos s hs
  · right
    obtain ⟨hbef, hcross, -, hsv1, hσv, ⟨R, hRx, hRsv⟩, hctlOT, hsolOT⟩ := hpost hsvS
    have hD0 : 0 < c.D := c.pos
    set S' := min S (sv + c.D) with hS'def
    have hS'0 : 0 ≤ S' := le_min hS0 (by linarith)
    have hsvS' : sv ≤ S' := le_min hsvS (by linarith)
    have hS'S : S' ≤ S := min_le_left _ _
    have hcrossZ : BoussinesqBlowup.overTilt ψ₀ (flatControl sv) (T'.pl.zOf k sv).C = 1 := by
      rw [hzC]; exact hcross
    have hCpostS : ∀ s ∈ Icc sv S', ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf k s).C := by
      intro s hs
      have hsI : s ∈ Icc 0 S := ⟨hsv0.le.trans hs.1, hs.2.trans hS'S⟩
      rw [hzC]
      exact hCpost _ (hofI s hsI) ⟨sv, ⟨hsv0.le, by rw [hslow_of]; exact hs.1⟩, hcross⟩
    have hpre := dressedPrefix_facts_at hW ψ₀ c₀ Θ₀ wb hbox d hd1 hRB (T'.pl.zOf k) S' sv σv c.D
        hS'0 hsv0 hD0 hcD'
      (by rw [hz0, hwbΘ])
      (by rw [min_eq_right hsvS']; rw [min_eq_right hsvS] at hsolpre; exact hsolpre)
      (by rw [min_eq_right hsvS']; intro s
           hs; rw [min_eq_right hsvS] at hbefore; exact hbefore s hs)
      (fun _ ↦ ⟨hcrossZ, hsv1, hσv, ⟨R, hRx, hRsv⟩, by grind⟩)
      (fun _ ↦ min_le_right _ _) hCpostS
    obtain ⟨_, -, -, -, hc, hd⟩ := hpre
    obtain ⟨_, hcot, _, -, hsvI, _⟩ := hc hsvS'
    obtain ⟨y, hy, hzy, hyfacts⟩ := hd hsvS'
    have hy' : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) c.D R.sv d
        (R.x R.sv) y := by
      rw [hRx, hRsv, ← hσv]; exact hy
    have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
      fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
    have hηb : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
    have hSDmem : sv + c.D ∈ Icc sv (sv + c.D) := ⟨by linarith, le_rfl⟩
    have hyC : 0 < (y (R.sv + c.D)).C := by
      rw [hRsv]
      have hC := (hyfacts (sv + c.D) hSDmem).2.1
      have hC0 := (hc hsvS').1
      linarith only [hC, hC0, hcot]
    have hyΦ : 1 ≤ (y (R.sv + c.D)).Φ := by
      rw [hRsv]
      have hΦ := (hyfacts (sv + c.D) hSDmem).2.2
      have hΦ0 := (hc hsvS').2.2.1
      linarith only [hΦ, hΦ0]
    obtain ⟨h, hh⟩ := ReducedSystem.holdTrajectory_exists ψ₀ hψ₀ (by linarith) d hd1
        heps hRB.lam hηb
        (R.sv + c.D) (y (R.sv + c.D)) hyC hyΦ
    let M : ReducedSystem.FlatManoeuvre ψ₀ c₀ Θ₀ wb d := ⟨R, c.D, hD0, y, hy', h, hh⟩
    have hMSD : M.SD = sv + c.D := by change R.sv + c.D = _; rw [hRsv]
    have hminS : min S M.SD = S' := by rw [hMSD]
    have htraj : ∀ s ∈ Icc 0 S', M.traj s = T'.pl.zOf k s := by
      intro s hs
      change (if s ≤ M.R.sv then M.R.x s else if s ≤ M.R.sv + M.D then M.y s else M.h s) = _
      by_cases h1 : s ≤ R.sv
      · rw [ite_eq_left h1]; exact congrFun hRx s
      · rw [ite_eq_right h1, ite_eq_left (show s ≤
            R.sv + c.D by rw [hRsv]; exact hs.2.trans (min_le_right _ _))]
        push Not at h1
        exact (hzy ⟨by rw [← hRsv]; exact h1.le, hs.2⟩).symm
    refine ⟨M, rfl, by rw [hMSD]; linarith [hsvI.1], by rw [hminS]; exact htraj,
      fun s hs ↦ by rw [hminS] at hs; rw [htraj s hs]; exact hzΘpos s ⟨hs.1, hs.2.trans hS'S⟩,
        fun hSDS ↦ ?_⟩
    have hSDS' : sv + c.D ≤ S := by rw [← hMSD]; exact hSDS
    have hS'eq : S' = sv + c.D := min_eq_right hSDS'
    have hlen : S ≤ sv + c.D + 1 / 20 := hov sv ⟨hsv0, hbef, hcross⟩
    have hC0pos : 0 < ψ₀ / Real.tan ψ₀ := by linarith [hcot]
    have hCplat : ∀ s ∈ Icc (sv + c.D) S, ψ₀ / Real.tan ψ₀ ≤ (T'.pl.zOf k s).C := by
      intro s hs
      have hsI : s ∈ Icc 0 S := ⟨by linarith [hs.1], hs.2⟩
      rw [hzC]
      exact hCpost _ (hofI s hsI) ⟨sv, ⟨hsv0.le, by rw [hslow_of]; linarith [hs.1]⟩, hcross⟩
    have hq : ∀ s ∈ Ioo (sv + c.D) S,
        BoussinesqBlowup.torque ψ₀ (T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)
        (T'.pl.zOf k s).C = 0 :=
      hfam_of_Lr_aux_holdTorqueAlong T' k sv σv c.D S hψ₀.ne' hD0.le hctl
        (fun s hs ↦ by
          have := hCplat s ⟨hs.1.le, hs.2⟩; rw [hzC] at this; linarith)
        hsv0.le
    have hsolP : ReducedSystem.SolvesDressedRs ψ₀ d (fun s ↦
        T'.pl.tauTilt k (T'.pl.ofSlow k s) / ψ₀)
        (T'.pl.zOf k) (sv + c.D) S :=
      ⟨hsol.1.mono (Icc_subset_Icc (by linarith) le_rfl), fun s hs ↦
        hsol.2 s ⟨by linarith [hs.1], hs.2⟩⟩
    obtain ⟨-, hgain⟩ := hfam_of_Lr_aux_holdLogGain ψ₀ hψ₀ d _ (T'.pl.zOf k) (sv + c.D) S hsolP
        0.0015 (by norm_num)
      (fun s _ ↦ hRB.eps2 s) hq (ψ₀ / Real.tan ψ₀) hC0pos hCplat (fun s hs ↦
        hzΘpos s ⟨by linarith [hs.1], hs.2⟩)
    obtain ⟨hVanti, -, hdip⟩ :=
      overTilt_dip_floor hW ψ₀ c₀ Θ₀ wb hbox d hd1 hRB R c.D ⟨hD0, hcD'⟩ y hy'
    obtain ⟨-, -, hrv, -⟩ := hW.realizedBig.crossing ψ₀ c₀ Θ₀ wb hbox d hd1 hRB R
    have hysv : y sv = T'.pl.zOf k sv := (hzy ⟨le_rfl, hsvS'⟩).symm
    have hRsv' : R.x R.sv = T'.pl.zOf k sv := by rw [hRx, hRsv]
    have hzSD : T'.pl.zOf k (sv + c.D) = y (sv + c.D) := hzy ⟨by linarith, by rw [hS'eq]⟩
    have hΘsv : 0 < (T'.pl.zOf k sv).Θ := hzΘpos sv ⟨hsv0.le, hsvS⟩
    have hVle : (y (sv + c.D)).V ≤ (y sv).V :=
      hVanti (by rw [hRsv]; exact ⟨le_rfl, by linarith⟩)
        (by rw [hRsv]; exact ⟨by linarith, le_rfl⟩) (by linarith)
    have hΘge : (1 - 0.43) * (y sv).Θ ≤ (y (sv + c.D)).Θ :=
      hdip sv (sv + c.D) (by rw [hRsv]) (by linarith) (by rw [hRsv])
    have hrsv : (T'.pl.zOf k sv).V / (T'.pl.zOf k sv).Θ ≤ 0.2981 := by rw [← hRsv']; exact hrv.2
    intro s hs
    have hsI : s ∈ Icc (sv + c.D) S := ⟨by rw [← hMSD]; exact hs.1, hs.2⟩
    have hg := hgain s hsI
    have hnum := hfam_of_Lr_aux_plateauNum (ψ₀ / Real.tan ψ₀) (T'.pl.zOf k (sv + c.D)).V
        (T'.pl.zOf k (sv + c.D)).Θ
      (T'.pl.zOf k sv).V (T'.pl.zOf k sv).Θ (s - (sv + c.D)) hcot hΘsv
        (by rw [hzSD, ← hysv]; exact hVle)
      (by rw [hzSD, ← hysv]; exact hΘge) hrsv (by linarith [hsI.1]) (by linarith [hsI.2])
    have hSDeq : T'.pl.ofSlow k M.SD = T'.pl.ofSlow k (sv + c.D) := by rw [hMSD]
    rw [hSDeq, ← growth_tail_ring_aux_zOf T' k s, ← growth_tail_ring_aux_zOf T' k (sv + c.D)]
    linarith

end Tower
end EulerBlowup.Ring
