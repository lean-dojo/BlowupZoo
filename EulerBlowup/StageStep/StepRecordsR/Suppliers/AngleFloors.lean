/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.StageStep.NextStage.OlderLayerInputs

public import EulerBlowup.StageStep.StepRecordsR.FrameSuppliers
import CAS.CEGA

/-!
# Amplitude and angle floors along a ring stage

Under the stage records the flat amplitudes of the node backgrounds of the landed layers lie
between `1` and their gauge (`sfR_adapt_aux_Aflat_built`). The angle of layer `k` is bounded below
by a power of the frequency below (`sfR_adapt_aux_psi0k_floor`), and so is the angle of the child
along a partial run (`sfR_adapt_aux_psi0next_floor`). We also prove the power comparison
`sfR_adapt_aux_beats`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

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

/-- Under the stage records the flat amplitudes of the node backgrounds of the landed layers lie
between 1 and their gauge `P_n`. -/
theorem sfR_adapt_aux_Aflat_built (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cε En : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (s : ℝ)
    (hrecs : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) :
    ∀ n, 1 ≤ n → n ≤ k → 1 ≤ (T'.nbg n s).Aflat ∧ (T'.nbg n s).Aflat ≤
      (T'.pl.P n).gauge (Cr (T'.pl.P n).β) := by
  intro n hn1 hnk
  have h : T'.StagePDEAtRing Cr n s := (hrecs.2.2.1 n hn1 hnk).1
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := h
  exact hH.gauge.Aflat

/-- `2 log N_k ≤ log N_{k+1}` means `N_k² ≤ N_{k+1}`. -/
theorem sfR_adapt_aux_N_sq {T : TowerData g κc Pr} {k : ℕ} (pn : LayerParams)
    (hlam2 : 2 * Real.log (T.pl.N k) ≤ Real.log pn.N) :
    T.pl.N k ^ 2 ≤ pn.N := by
  have hN : 0 < T.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hpn : 0 < pn.N := pn.N_pos
  rw [← Real.log_le_log_iff (by positivity) hpn, Real.log_pow]; push_cast; linarith

/-- An absorption bound `N ^ (-β) P ≤ ε` with `N > 0` bounds `P` by `ε N ^ β`. -/
private theorem le_mul_rpow_of_rpow_neg_mul_le {N P β ε : ℝ} (hN : 0 < N)
    (h : N ^ (-β) * P ≤ ε) : P ≤ ε * N ^ β := by
  have e : N ^ (-β) = (N ^ β)⁻¹ := Real.rpow_neg hN.le β
  rw [e, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hN _)] at h
  linarith

/-- For `k ≥ 2` with `N_{k-1}^(-β) P ≤ 10⁻⁶`, the angle of layer `k` is at least
`10⁶ N_{k-1}^(-3β/2)`. -/
theorem sfR_adapt_aux_psi0k_floor {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} (hk2 : 2 ≤ k)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hfloor : T.pl.N (k - 1) ^ (-((T.pl.P (k - 1)).β) / 2) ≤ T.pl.psi0 k * T.pl.gaugeJ Cn (k - 1))
    (habs : T.pl.N (k - 1) ^ (-(T.pl.P (k - 1)).β) * T.pl.gaugeJ Cn (k - 1) ≤ 1e-6) :
    1e6 * T.pl.N (k - 1) ^ (-(3 * (T.pl.P (k - 1)).β / 2)) ≤ T.pl.psi0 k := by
  set N := T.pl.N (k - 1)
  set β := (T.pl.P (k - 1)).β
  set P := T.pl.gaugeJ Cn (k - 1) with hPdef
  have hN1 : 1 < N := by
    have h4 := hlogN4 (k - 1) (by omega) (by omega)
    by_contra h; push Not at h
    have : Real.log N ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1)).le h
    linarith
  have hN0 : 0 < N := by linarith
  have hβ0 : 0 < β := (T.pl.P (k - 1)).β_pos
  have hP0 : 0 < P := by
    rw [hPdef]; unfold Tower.TowerData.gaugeJ
    exact Real.rpow_pos_of_pos (by linarith [hlogN4 (k - 1) (by omega) (by omega)]) _
  have hNb : 0 < N ^ β := Real.rpow_pos_of_pos hN0 _
  have hPle : P ≤ 1e-6 * N ^ β := le_mul_rpow_of_rpow_neg_mul_le hN0 habs
  have hψ : N ^ (-β / 2) / P ≤ T.pl.psi0 k := by rw [div_le_iff₀ hP0]; exact hfloor
  have hpow : N ^ (-(3 * β / 2)) = N ^ (-β / 2) / N ^ β := by cas
  calc 1e6 * N ^ (-(3 * β / 2)) = N ^ (-β / 2) / (1e-6 * N ^ β) := by rw [hpow]; field_simp; ring
    _ ≤ N ^ (-β / 2) / P := div_le_div_of_nonneg_left (Real.rpow_nonneg hN0.le _) hP0 hPle
    _ ≤ T.pl.psi0 k := hψ

/-- Floor for the next angle: if `ψ₀(k) ≥ F_k > 0`, the child angle is at least
`52 (F_k / (182.4 N_k^β))^(1/2)`. -/
theorem stepFactsR_suppliers_aux_psi0next_floorP {T : TowerData g κc Pr}
    {Cn : ℝ → ℝ} {k : ℕ}
    (pde : PDEIface g κc Pr)
    (hS : T.State pde Cn k) (hκ : 0 < κc) (hk2 : 2 ≤ k)
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    {Fk : ℝ} (hFk : 0 < Fk) (hψk : Fk ≤ T.pl.psi0 k) :
    52 * (Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β)) ^ (1 / 2 : ℝ) ≤ T'.pl.psi0 (k + 1) := by
  have hSR := hS.1
  have hk0 : k ≠ 0 := by omega
  obtain ⟨-, -, hAhi⟩ := sfR_adapt_aux_Aflat_k pde hS
  have hA : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAprev : 1 ≤ T.pl.Aflat (k - 1) :=
    rInputsRing_at_ofPDE_aux_aflat1 _ _ _ hSR (k - 1) (by omega)
  have hfrak : 0 < T.pl.frakA k := by unfold Tower.TowerData.frakA; positivity
  have hρ : T.pl.rho k = T.pl.Aflat k / T.pl.Aflat (k - 1) := rfl
  have hρle : T.pl.rho k ≤ T.pl.Aflat k := by rw [hρ]; exact div_le_self hA.le hAprev
  have hρpos : 0 < T.pl.rho k := by rw [hρ]; positivity
  have hθ : T.pl.steerSched (k + 1) = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^
      (-(1 / 2 : ℝ)) := by
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hψ : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hP, hpns]
  have hahi : pn.aPrev ≤ Real.exp 0.123 * T.pl.frakA k := by
    unfold Tower.TowerData.frakA; nlinarith [hpa.2]
  have ha0 : 0 < pn.aPrev := pn.aPrev_pos
  have h1 : (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) ≤ pn.aPrev ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha0 hahi (by norm_num)
  have hcomb : T.pl.steerSched (k + 1) * (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) =
      55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) := by
    rw [hθ, Real.mul_rpow (Real.exp_pos _).le hfrak.le, ← Real.exp_mul]
    have e1 : T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by cas
    have e2 : (0.123 : ℝ) * -(1 / 3) = -0.041 := by norm_num
    rw [e2]
    calc 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^ (-(1 / 2 : ℝ)) * (Real.exp (-0.041) *
        T.pl.frakA k ^ (-(1 / 3 : ℝ)))
        = 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) *
          (T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) := by ring
      _ = _ := by rw [e1, mul_one]
  have hθpos : 0 < T.pl.steerSched (k + 1) := by rw [hθ]; positivity
  have hlow : 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ T'.pl.psi0 (k + 1) := by
    rw [hψ, ← hcomb]; exact mul_le_mul_of_nonneg_left h1 hθpos.le
  have hNβ : (T.pl.P k).thetaPark * T.pl.N k = T.pl.N k ^ (T.pl.P k).β := by
    have hN : T.pl.N k = (T.pl.P k).N := by unfold Tower.TowerData.N; rw [ite_eq_right hk0]
    have hNp : 0 < (T.pl.P k).N := (T.pl.P k).N_pos
    rw [hN]; unfold LayerParams.thetaPark
    rw [show (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N =
        (T.pl.P k).N ^ (-1 + (T.pl.P k).β) * (T.pl.P k).N ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hNp]; congr 1; ring
  have hNβpos : 0 < T.pl.N k ^ (T.pl.P k).β :=
    Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k) _
  have hAle : T.pl.Aflat k ≤ 182.4 * T.pl.N k ^ (T.pl.P k).β / Fk := by
    rw [le_div_iff₀ hFk, ← hNβ]
    calc T.pl.Aflat k * Fk ≤ T.pl.Aflat k * T.pl.psi0 k := mul_le_mul_of_nonneg_left hψk hA.le
      _ ≤ 182.4 * ((T.pl.P k).thetaPark * T.pl.N k) := hAhi
  have hρle' : T.pl.rho k ≤ 182.4 * T.pl.N k ^ (T.pl.P k).β / Fk := hρle.trans hAle
  have hq : 0 < Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β) := by positivity
  have hinv : (Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β)) ^ (1 / 2 : ℝ) ≤
      T.pl.rho k ^ (-(1 / 2 : ℝ)) := by
    have e : Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β) = (182.4 * T.pl.N k ^ (T.pl.P k).β / Fk)⁻¹ := by
      rw [inv_div]
    rw [e, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hρpos hρle' (by norm_num)
  have hexp : (52 : ℝ) ≤ 55.2 * Real.exp (-0.041) := by cega
  calc 52 * (Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β)) ^ (1 / 2 : ℝ)
      ≤ 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul hexp hinv (Real.rpow_nonneg hq.le _) (by positivity)
    _ ≤ T'.pl.psi0 (k + 1) := hlow

/-- The floor `52 (F_k / (182.4 N_k^β))^(1/2)` for the child angle along a partial run. -/
theorem sfR_adapt_aux_psi0next_floor {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (pde : PDEIface g κc Pr) (K : KOp)
    (hS : T.State pde Cn k) (hκ : 0 < κc) (hk2 : 2 ≤ k)
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    {Fk : ℝ} (hFk : 0 < Fk) (hψk : Fk ≤ T.pl.psi0 k) :
    52 * (Fk / (182.4 * T.pl.N k ^ (T.pl.P k).β)) ^ (1 / 2 : ℝ) ≤ T'.pl.psi0 (k + 1) :=
  stepFactsR_suppliers_aux_psi0next_floorP pde hS hκ hk2 T' pn
    (sfR_book_aux_pn_eq pde K T T' k c pn t₁ hrun hpns) hpns hpa
    hFk hψk

/-- Power comparison: with `N^(-β) P ≤ 10⁻⁶`, `c ≥ 1/P` and `(A + B + 4) β ≤ 2`,
`N^(-2+3β) ≤ c N^(-Aβ) P^(-B)`. -/
theorem sfR_adapt_aux_beats {N P β c A B : ℝ} (hN : 1 < N) (hP : 1 ≤ P)
    (habs : N ^ (-β) * P ≤ 1e-6)
    (hc : 1 / P ≤ c) (hB : 0 ≤ B) (hAB : (A + B + 4) * β ≤ 2) :
    N ^ (-2 + 3 * β) ≤ c * N ^ (-(A * β)) * P ^ (-B) := by
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  have hNb : 0 < N ^ β := Real.rpow_pos_of_pos hN0 _
  have hPle : P ≤ N ^ β := by
    have h := le_mul_rpow_of_rpow_neg_mul_le hN0 habs
    nlinarith
  have hc' : P ^ (-(1 : ℝ)) ≤ c := by rw [Real.rpow_neg_one]; simpa [one_div] using hc
  have hPB : (N ^ β) ^ (-B) ≤ P ^ (-B) := Real.rpow_le_rpow_of_nonpos hP0 hPle (by linarith)
  have hP1 : (N ^ β) ^ (-(1 : ℝ)) ≤ P ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hP0 hPle (by norm_num)
  have hrhs : (N ^ β) ^ (-(1 : ℝ)) * N ^ (-(A * β)) * (N ^ β) ^ (-B) ≤
      c * N ^ (-(A * β)) * P ^ (-B) := by
    have h1 : 0 ≤ N ^ (-(A * β)) := Real.rpow_nonneg hN0.le _
    have h2 : 0 ≤ (N ^ β) ^ (-B) := Real.rpow_nonneg hNb.le _
    have h3 : 0 ≤ c := le_trans (by positivity) hc
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hP1.trans hc') h1) hPB h2 (by positivity)
  have hlhs : (N ^ β) ^ (-(1 : ℝ)) * N ^ (-(A * β)) * (N ^ β) ^ (-B) =
      N ^ (-((A + B + 1) * β)) := by
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le,
        ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring
  have hmono : N ^ (-2 + 3 * β) ≤ N ^ (-((A + B + 1) * β)) :=
    Real.rpow_le_rpow_of_exponent_le hN.le (by nlinarith)
  exact hmono.trans (hlhs ▸ hrhs)

end Chain
end Tower
end EulerBlowup.Ring
