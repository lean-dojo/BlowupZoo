/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.HoldMassLetters
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Framework.StageAux.RecoverG

public import AffineCore.Skeleton.Proofs.StageAnalysis.OldStrainDriftAlong.AngleWindows

/-!
# Amplitude and gradient drift of the older layers

We bound the drift along the curve of the amplitude and of the gradient ratio of every older layer
`i + 2 ≤ n`. The log amplitude moves from its planting value by at most the rate cap `c3dLogPRate`
over the stage (`c3d_logP_drift_of`), and `c3d_logPRate_le` bounds that cap by
`kLogPRate σ_i² s_{i+1} / σ_{i+1}`. The gradient ratio is its planting value times `e^w` with `w`
controlled by the drift rates (`c3d_ratio_exp_of`), which gives the gradient clause of part (d)
(`c3d_aDrift_of`) and the hold of the lowest layer (`c3d_A_layerOne`).
-/

public section

noncomputable section

open Set


namespace AffineCore.StageAnalysis
namespace OldStrainDriftAlongStatement

open Skeleton.StageAux Protocol

section AFamily

open BoxesGrowth GrowthRates

/-- Along a solution of the stage field on which the amplitude `-Θ_i` stays positive, the log
amplitude moves at most at the rate `R` that bounds `|a_i Ω_i / Θ_i|`:
`|log (P_i(t) / P_i(a))| ≤ R (t - a)`. It integrates the log amplitude rate in `c3d_logP_drift_of`
and `c3p_logP_drift`. -/
theorem c3d_abs_log_Pamp_le {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a c : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m)
    (hP : ∀ t ∈ Icc a c, 0 < Readings.Pamp (x t) i) {R : ℝ}
    (hrate : ∀ t ∈ Ioo a c, |Readings.acoef eta P t (x t) i * Readings.slope (x t) i| ≤ R) :
    ∀ t ∈ Icc a c, |Real.log (Readings.Pamp (x t) i / Readings.Pamp (x a) i)| ≤ R * (t - a) := by
  have hcont : ContinuousOn (fun s ↦ Real.log (Readings.Pamp (x s) i)) (Icc a c) :=
    (continuousOn_Pamp_of_solvesOn hx i).log fun s hs ↦ (hP s hs).ne'
  have h := RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hcont
    (fun s hs ↦ hasDerivAt_log_Pamp_of_solvesOn hx i hs (hP s (Ioo_subset_Icc_self hs))) hrate
  intro t ht
  rw [Real.log_div (hP t ht).ne' (hP a ⟨le_rfl, ht.1.trans ht.2⟩).ne']
  exact h t ht

/-- The rate `|a_i Ω_i / Θ_i|` of the log amplitude of a layer whose covector and those below point
upward is at most `(B₀ + Σ_{l<i} capA_l capθ_l) capΩ / Alo`, where `B₀` bounds the base term of the
growth coefficient, `capA_l` the older gradients, `capθ_l` their angles to layer `i`, `capΩ` the
vorticity of layer `i` and `Alo` is a lower bound for its gradient. It supplies the rate `R` of
`c3d_abs_log_Pamp_le` in `c3d_logP_drift_of` and `c3p_logP_drift`. -/
theorem c3d_abs_acoef_slope_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (x : StageState m)
    (i : Fin m) (hζ2 : 0 < Readings.zeta P x i 1)
    (hchart : ∀ l : Fin m, l < i → 0 < Readings.zeta P x l 1) (hPi : 0 < Readings.Pamp x i)
    {B0 : ℝ} (hB0 : |P.A0 * Real.sin (Real.arcsin (Readings.ehat P x i 0) + x.psi)| ≤ B0)
    {capA capθ : Fin m → ℝ} {capΩ Alo : ℝ} (hAlo : 0 < Alo)
    (hramp : ∀ l : Fin m, l < i → |Readings.ramp eta P t l| ≤ 1)
    (hAl0 : ∀ l : Fin m, l < i → 0 ≤ Readings.Aamp P x l)
    (hAl : ∀ l : Fin m, l < i → Readings.Aamp P x l ≤ capA l)
    (hθ : ∀ l : Fin m, l < i → |OldStrainState.thetaIdx P x l i| ≤ capθ l)
    (hΩ : |x.Omega i| ≤ capΩ) (hAi : Alo ≤ Readings.Aamp P x i) :
    |Readings.acoef eta P t x i * Readings.slope x i| ≤
      (B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0) * capΩ / Alo := by
  have hζ : Readings.zeta P x i ≠ 0 := fun h ↦ by rw [h] at hζ2; exact lt_irrefl _ hζ2
  have hn : 0 < ‖Readings.zeta P x i‖ := norm_pos_iff.2 hζ
  have hAi0 : 0 < Readings.Aamp P x i := hAlo.trans_le hAi
  have hN : 0 < P.Nlay i := by
    unfold Readings.Aamp at hAi0
    rcases le_or_gt (P.Nlay i) 0 with h | h
    · exfalso
      have : P.Nlay i * ‖Readings.zeta P x i‖ * Readings.Pamp x i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hn.le) hPi.le
      linarith
    · exact h
  have hG : |GrowthReadings.calGState eta P t x i| ≤
      B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0 := by
    unfold GrowthReadings.calGState
    refine (abs_add_le _ _).trans (add_le_add hB0 ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    by_cases hl : l < i
    · rw [ite_eq_left hl, ite_eq_left hl, abs_mul, abs_mul, abs_of_nonneg (hAl0 l hl)]
      have hsin : |Real.sin (Real.arcsin (Readings.ehat P x i 0) -
          Real.arcsin (Readings.ehat P x l 0))| ≤
          capθ l := by
        refine (Real.abs_sin_le_abs).trans ?_
        have e : Real.arcsin (Readings.ehat P x i 0) - Real.arcsin (Readings.ehat P x l 0) =
            OldStrainState.thetaIdx P x l i := rfl
        rw [e]; exact hθ l hl
      calc |Readings.ramp eta P t l| * Readings.Aamp P x l *
            |Real.sin (Real.arcsin (Readings.ehat P x i 0) - Real.arcsin (Readings.ehat P x l 0))|
          ≤ 1 * capA l * capθ l :=
            mul_le_mul (mul_le_mul (hramp l hl) (hAl l hl) (hAl0 l hl) zero_le_one)
                hsin (abs_nonneg _)
              (mul_nonneg zero_le_one ((hAl0 l hl).trans (hAl l hl)))
        _ = capA l * capθ l := by ring
    · rw [ite_eq_right hl, ite_eq_right hl, abs_zero]
  have hcap0 : 0 ≤ B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0 := (abs_nonneg _).trans hG
  have hcapΩ : 0 ≤ capΩ := (abs_nonneg _).trans hΩ
  have hΘ : |x.Theta i| = Readings.Pamp x i := by
    unfold Readings.Pamp; rw [abs_of_neg (by unfold Readings.Pamp at hPi; linarith)]
  rw [GrowthReadings.acoef_eq_calGState_div eta P t x i hζ2 hchart, Readings.slope, abs_mul,
      abs_div, abs_div, hΘ,
    abs_of_pos (mul_pos hN hn)]
  have hA : Readings.Aamp P x i = P.Nlay i * ‖Readings.zeta P x i‖ * Readings.Pamp x i := rfl
  calc |GrowthReadings.calGState eta P t x i| / (P.Nlay i * ‖Readings.zeta P x i‖) *
        (|x.Omega i| / Readings.Pamp x i)
      ≤ (B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0) /
        (P.Nlay i * ‖Readings.zeta P x i‖) *
          (capΩ / Readings.Pamp x i) :=
        mul_le_mul (div_le_div_of_nonneg_right hG (by positivity))
          (div_le_div_of_nonneg_right hΩ hPi.le)
          (by positivity) (by positivity)
    _ = (B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0) * capΩ / Readings.Aamp P x i := by
        grind
    _ ≤ (B0 + ∑ l : Fin m, if l < i then capA l * capθ l else 0) * capΩ / Alo := by
        rw [div_le_div_iff₀ hAi0 hAlo]
        exact mul_le_mul_of_nonneg_left hAi (mul_nonneg hcap0 hcapΩ)

/-- Scalar step of the amplitude hold window: if `u, v ≥ 0`, `u + 2v ≤ K`, `cl ≥ 0` and
`K + cl ≤ A ≤ 1/4`, then `1 - A ≤ (1 - cl - u) e^{-v}` and `(1 + u) e^v ≤ 1 + A`. It closes the hold
windows of the gradient ratios in `c3d_APL_of` and `c3d_A_layerOne`. -/
theorem c3d_exp_budget {u v K A cl : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huv : u + 2 * v ≤ K)
    (hKA : K + cl ≤ A) (hc : 0 ≤ cl) (hA : A ≤ 1 / 4) :
    (1 - A ≤ (1 - cl - u) * Real.exp (-v)) ∧ (1 + u) * Real.exp v ≤ 1 + A := by
  constructor
  · have h1 := Real.add_one_le_exp (-v)
    have h2 : 0 ≤ 1 - cl - u := by linarith
    have h3 : (1 - cl - u) * (1 - v) ≤ (1 - cl - u) * Real.exp (-v) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    nlinarith
  · have hv1 : v ≤ 1 := by linarith
    have hexp : Real.exp v ≤ 1 + v + v ^ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hv0]; exact hv1)
      have := (abs_le.1 h).2
      linarith
    have h3 : v * (v + u + u * v) ≤ v := by nlinarith
    calc (1 + u) * Real.exp v ≤
          (1 + u) * (1 + v + v ^ 2) := mul_le_mul_of_nonneg_left hexp (by linarith)
      _ ≤ 1 + A := by linarith

/-- The cap on the growth coefficient of layer `i` along the curve: the base gradient `A₀` times its
angle cap `2 Cϑ s_1 + eThetaCap 0 i`, plus the older gradient caps `(1 + 2ε) σ_{l+1}²` times their
angle caps `eThetaCap l i`. -/
@[expose] def c3dLogPNum (Q : RecCtx) (i : Fin (Q.n + 1)) : ℝ :=
  Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i) +
    ∑ l : Fin (Q.n + 1), if l < i then
      (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0

/-- The rate cap of the log amplitude of layer `i`: `c3dLogPNum i` times the vorticity cap
`2 CW σ_{i+1}`, divided by the gradient floor `(1 - 2ε) σ_{i+1}²`. -/
def c3dLogPRate (Q : RecCtx) (i : Fin (Q.n + 1)) : ℝ :=
  (Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i) +
      ∑ l : Fin (Q.n + 1), if l < i then
        (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0) *
    (2 * Q.W.CW * Q.c3S.sigma (i.val + 1)) / ((1 - 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2)

/-- Along the curve the amplitude `-Θ_i` of every older layer `i + 2 ≤ n` is positive, by its
gradient band. -/
theorem c3d_Pamp_pos_of (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) :
    0 < Readings.Pamp (Q.x t) i := by
  have hb := (Q.box_old ht i hi).2.2.1
  have hε4 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  exact CarriedDrift.c3_Pamp_pos Q.Sn.P (fun l ↦ Q.c3S.sigma (l.val + 1)) (Q.x t) i
      (a := 2 * Q.eps) (by linarith)
    (hσ (i.val + 1) (by omega)) (hN i) (by unfold ampRatio; exact hb)

/-- Along the curve the angle from layer `k` to a landed layer `i ≥ k` lies in
`[0, eThetaCap k i]`, the nonnegativity of the tilts coming from the boxes themselves. -/
theorem c3d_thetaIdx_of (Q : RecCtx) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (k i : Fin (Q.n + 1))
    (hki : k ≤ i) (hi : i.val + 1 ≤ Q.n) :
    0 ≤ OldStrainState.thetaIdx Q.Sn.P (Q.x t) k i ∧ |OldStrainState.thetaIdx Q.Sn.P (Q.x t) k i| ≤
      RecCtx.eThetaCap Q k i := by
  have hcv : 0 < Q.W.cvth := Q.hW.cvth_pos
  have h := OldStrainState.abs_thetaIdx_le Q.Sn.P (Q.x t) k i hki
    (hi := fun l ↦ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1)) (fun l _ hli ↦ ?_)
  · exact h
  · have hl : l.val + 1 ≤ Q.n := by have := Fin.le_def.1 hli; omega
    obtain ⟨hlo, hhi⟩ := Q.box_vth ht l hl
    have hcoef : 0 < 2 * Q.W.Cvth - Q.W.cvth / 2 := by linarith [Q.hW.Cvth_gt, Q.hW.cvth_lt]
    have hprod : 0 ≤ (2 * Q.W.Cvth - Q.W.cvth / 2) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) := by
      linarith
    have hs : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) := (mul_nonneg_iff_of_pos_left hcoef).1 hprod
    exact ⟨le_trans (by nlinarith) hlo, hhi⟩

/-- Along the curve the log amplitude of an older layer `i + 2 ≤ n` moves from its planting value by
at most `c3dLogPRate i` per unit time, given that the covectors of the landed layers point
upward. -/
private theorem c3d_logP_drift_of (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hchart : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ l : Fin (Q.n + 1), l.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x s) l 1)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Real.log (Readings.Pamp (Q.x t) i / Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) i)| ≤
      c3dLogPRate Q i * (t - Q.c3S.tIn (Q.n + 1)) := by
  have hε4 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hA0 : 0 ≤ Q.P.A0 := by linarith [Q.hP.one_le_A0]
  have hA0e : Q.Sn.P.A0 = Q.P.A0 := by
    unfold RecCtx.Sn RecCtx.c3pd
    rw [← InitGeneric.stageOut_P_eq, Skeleton.ReadoutDict.stageOut_P_A0_eq]
  have hcW : 0 < Q.W.cW := Q.hW.cW_pos
  have hCv : 1 < Q.W.Cvth := Q.hW.Cvth_gt
  have hxI : ODE.SolvesOn _ _ (Q.c3S.tIn (Q.n + 1)) t Q.x := Q.hx'.mono le_rfl ht.2
  have hP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ l : Fin (Q.n + 1), l.val + 2 ≤ Q.n →
      0 < Readings.Pamp (Q.x s) l := fun s hs l hl ↦ c3d_Pamp_pos_of Q hN hσ hs l hl
  refine c3d_abs_log_Pamp_le hxI i (fun s hs ↦ hP s ⟨hs.1, hs.2.trans ht.2⟩ i hi) (fun s hs ↦ ?_)
      t ⟨ht.1, le_rfl⟩
  have hsI : s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hσ' : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  obtain ⟨hΩlo, hΩhi, hAlo, hAhi⟩ := Q.box_old hsI i hi
  have hσ2 : 0 < Q.c3S.sigma (i.val + 1) ^ 2 := by positivity
  have hB0 : |Q.Sn.P.A0 * Real.sin (Real.arcsin (Readings.ehat Q.Sn.P (Q.x s) i 0) + (Q.x s).psi)| ≤
      Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i) := by
    rw [hA0e, abs_mul, abs_of_nonneg hA0]
    refine mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs).trans ?_) hA0
    have hrel : relTilt Q.Sn.P (Q.x s) 0 = tiltChart Q.Sn.P (Q.x s) 0 + (Q.x s).psi :=
      InitGrowth.relTilt_of_eq_zero _ _ rfl
    have e : Real.arcsin (Readings.ehat Q.Sn.P (Q.x s) i 0) + (Q.x s).psi =
        relTilt Q.Sn.P (Q.x s) 0 + OldStrainState.thetaIdx Q.Sn.P (Q.x s) 0 i := by
      rw [hrel]; unfold OldStrainState.thetaIdx tiltChart; ring
    rw [e]
    refine (abs_add_le _ _).trans
        (add_le_add ?_ (c3d_thetaIdx_of Q hsI 0 i (Fin.zero_le _) (by omega)).2)
    obtain ⟨hlo, hhi⟩ := Q.box_vth hsI 0 (by simp; omega)
    simp only [Fin.val_zero, zero_add] at hlo hhi
    have hcoef : 0 < 2 * Q.W.Cvth - Q.W.cvth / 2 := by linarith [Q.hW.Cvth_gt, Q.hW.cvth_lt]
    have hprod : 0 ≤ (2 * Q.W.Cvth - Q.W.cvth / 2) * Q.c3S.sTilt Q.P Q.N1 Q.k 1 := by linarith
    have hs1 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1 := (mul_nonneg_iff_of_pos_left hcoef).1 hprod
    rw [abs_le]
    constructor <;> nlinarith [Q.hW.cvth_pos]
  have hb := c3d_abs_acoef_slope_le Q.c3pd.pr.eta Q.Sn.P s (Q.x s) i (hchart s hsI i (by omega))
    (fun l hl ↦ hchart s hsI l (by have := Fin.lt_def.1 hl; omega)) (hP s hsI i hi) hB0
    (capA := fun l ↦ (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2)
    (capθ := fun l ↦ RecCtx.eThetaCap Q l i)
    (capΩ := 2 * Q.W.CW * Q.c3S.sigma (i.val + 1))
    (Alo := (1 - 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2)
    (mul_pos (by linarith) hσ2) ?_ ?_ ?_ ?_ ?_ ?_
  · exact hb.trans (le_of_eq rfl)
  · intro l _
    have h := RecoverGParentCore.eta_mem_unit Q.hP (Q.Sn.P.Gam l * (s - Q.Sn.P.tin l))
    have e : Readings.ramp Q.c3pd.pr.eta Q.Sn.P s l =
        Q.P.eta (Q.Sn.P.Gam l * (s - Q.Sn.P.tin l)) := rfl
    rw [e, abs_le]
    exact ⟨by linarith [h.1], h.2⟩
  · intro l hl
    have : l.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hl; omega
    unfold Readings.Aamp
    exact mul_nonneg (mul_nonneg (hN l).le (norm_nonneg _)) (hP s hsI l this).le
  · intro l hl
    have hl2 : l.val + 2 ≤ Q.n := by have := Fin.lt_def.1 hl; omega
    have h := (Q.box_old hsI l hl2).2.2.2
    have hσl : 0 < Q.c3S.sigma (l.val + 1) ^ 2 := by have := hσ (l.val + 1) (by omega); positivity
    rwa [div_le_iff₀ hσl] at h
  · intro l hl
    exact (c3d_thetaIdx_of Q hsI l i hl.le (by omega)).2
  · rw [abs_le]; constructor <;> nlinarith [hcW.le, hσ'.le]
  · rwa [le_div_iff₀ hσ2] at hAlo

/-- The constants of hypothesis (H) made of the letters: the landing tolerance of the gradient ratio
is `kClock εs`, the gradient rate of stage `q ≥ 2` is `kARate s_q σ_{q-1}`, and the log amplitude
rate of stage `q` is `kLogPRate σ_{q-1}² s_q / σ_q`. -/
theorem c3d_C_letters (Q : RecCtx) :
    (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aTolLand = Q.L.kClock * Q.epsS ∧
    (∀ q : ℕ, 2 ≤ q → (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) q =
        Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k q * Q.c3S.sigma (q - 1)) ∧
    (∀ q : ℕ, (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).logPRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) q =
        Q.L.kLogPRate * (Q.c3S.sigma (q - 1) ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k q / Q.c3S.sigma q)) :=
  ⟨rfl, fun q hq ↦ by
    change (if q = 1 then _ else _) = _
    rw [ite_eq_right (by omega)], fun _ ↦ rfl⟩

/-- The gradient rate of the first stage in hypothesis (H) is `kARate s_1 σ₀² / σ_1`. -/
theorem c3d_aRate_one (Q : RecCtx) :
    (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k) 1 =
      Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1 := by rfl

/-- The angle caps `eThetaCap k i` are nonnegative when the planting tilts are. -/
private theorem c3d_tsb_nonneg (Q : RecCtx)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (k i : Fin (Q.n + 1)) : 0 ≤ RecCtx.eThetaCap Q k i := by
  unfold RecCtx.eThetaCap
  refine Finset.sum_nonneg fun l _ ↦ ?_
  split_ifs
  · exact mul_nonneg (by linarith [Q.hW.Cvth_gt]) (hs0 (l.val + 1) (by omega) (by omega))
  · exact le_rfl

/-- The rate cap `c3dLogPRate i` of an older layer is nonnegative. -/
private theorem c3d_logPRate_nonneg (Q : RecCtx) (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) : 0 ≤ c3dLogPRate Q i := by
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε0 : 0 ≤ Q.eps := Q.hε.le
  have hA0 : 0 ≤ Q.P.A0 := by linarith [Q.hP.one_le_A0]
  have hCv : 0 ≤ Q.W.Cvth := by linarith [Q.hW.Cvth_gt]
  have hCW : 0 ≤ Q.W.CW := by linarith [Q.hW.CW_gt, Q.hW.vbar_gt]
  have hσ' : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  unfold c3dLogPRate
  refine div_nonneg (mul_nonneg
      (add_nonneg (mul_nonneg hA0 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCv)
    (hs0 1 le_rfl (by omega))) (c3d_tsb_nonneg Q hs0 0 i))) (Finset.sum_nonneg fun l _ ↦ ?_))
    (mul_nonneg (mul_nonneg (by norm_num) hCW) hσ'.le)) (mul_nonneg (by linarith) (sq_nonneg _))
  split_ifs
  · exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (c3d_tsb_nonneg Q hs0 l i)
  · exact le_rfl

/-- The amplitude clauses of part (d) for an older layer `i + 2 ≤ n`, given drift rates `Rρ_i` of
`log |ζ_i|` at most `kRhoRate σ_i s_{i+1}`, the domination of `c3dLogPRate`, and the elapsed time
bound `(c - t_in(i + 2)) σ_i ≤ CT`. Along the curve the amplitude `-Θ_i` stays positive, its log
moves from its landing value by at most `kLogPRate σ_i² s_{i+1} / σ_{i+1}` per unit time since the
landing, and for `i ≥ 1` the gradient ratio stays within `kAmpHold εs` of `1`. The log drift adds
the drift before planting from (H) to `c3d_logP_drift_of`, and the hold window combines the landing
tolerance `kClock εs`, the gradient rate of (H) and `c3d_exp_budget`. -/
theorem c3d_APL_of (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ l : Fin (Q.n + 1), l.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x s) l 1)
    {Rρ : Fin (Q.n + 1) → ℝ} (hRρ0 : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n → 0 ≤ Rρ i)
    (hrho : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n → ∀ t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c,
      |Readings.rho Q.Sn.P (Q.x t) i - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i| ≤
        Rρ i * (t - Q.c3S.tIn (Q.n + 1)))
    (hRρ : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n →
          Rρ i ≤ Q.L.kRhoRate * (Q.c3S.sigma i.val * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1)))
    (hlogdom : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n → c3dLogPRate Q i ≤
      Q.L.kLogPRate * (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
          Q.c3S.sigma (i.val + 1)))
    (hel : ∀ i : Fin (Q.n + 1), i.val + 2 ≤ Q.n →
          (Q.c - Q.c3S.tIn (i.val + 2)) * Q.c3S.sigma i.val ≤ Q.W.CT)
    (hsε : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n + 1 → Q.c3S.sTilt Q.P Q.N1 Q.k q ≤ Q.epsS)
    (hsep : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n → Q.c3S.sigma (q - 1) ≤ Q.epsS * Q.c3S.sigma q)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    0 < Readings.Pamp (Q.x t) i ∧
    |Real.log (Readings.Pamp (Q.x t) i / Q.c3S.Pamp (i.val + 1) (Q.c3S.tB (i.val + 1)))| ≤
      Q.L.kLogPRate * (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
        Q.c3S.sigma (i.val + 1)) *
        (t - Q.c3S.tB (i.val + 1)) ∧
    (1 ≤ i.val →
      1 - Q.L.kAmpHold * Q.epsS ≤ Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 ∧
      Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 ≤
        1 + Q.L.kAmpHold * Q.epsS) := by
  obtain ⟨hTol, hRate, hLogP⟩ := c3d_C_letters Q
  have H := Q.hHyp
  have hε0 := Q.hεs.le
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : Q.epsS ≤ 1 / 4 := Q.hsmall.epss_le_eps.trans hε14
  have hσi : 0 < Q.c3S.sigma i.val := hσ i.val (by omega)
  have hσ' : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  have hσ2 : 0 < Q.c3S.sigma (i.val + 1) ^ 2 := by positivity
  have hsi : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) := hs0 (i.val + 1) (by omega) (by omega)
  have hP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, 0 < Readings.Pamp (Q.x s) i :=
    fun s hs ↦ c3d_Pamp_pos_of Q hN hσ hs i hi
  have htB : Q.c3S.tB (i.val + 1) = Q.c3S.tIn (i.val + 2) :=
    (H.times (i.val + 1) (by omega) (by omega)).2.2.2
  have htBle : Q.c3S.tB (i.val + 1) ≤ Q.c3S.tIn (Q.n + 1) := by
    rw [htB]; exact CloseCarry.tIn_le_tIn H (i.val + 2) (Q.n + 1) (by omega) (by omega) le_rfl
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.htinc⟩
  have hrate0 := c3d_logPRate_nonneg Q hσ hs0 i hi
  have hlogdrift0 := c3d_logP_drift_of Q hN hσ hchart i hi ht
  have hlogdrift := hlogdrift0
  rw [Q.x_tIn_Pamp] at hlogdrift
  have hHlogP := H.logP (i.val + 1) (by omega) (by omega) (Q.c3S.tIn (Q.n + 1)) ⟨htBle, le_rfl⟩
  have hHPpos := H.P_pos_after (i.val + 1) (by omega) (by omega)
  have hPtin : 0 < Q.c3S.Pamp (i.val + 1) (Q.c3S.tIn (Q.n + 1)) := hHPpos _ ⟨htBle, le_rfl⟩
  have hPtB : 0 < Q.c3S.Pamp (i.val + 1) (Q.c3S.tB (i.val + 1)) := hHPpos _ ⟨le_rfl, htBle⟩
  rw [hLogP, Nat.add_sub_cancel] at hHlogP
  refine ⟨hP t ht, ?_, ?_⟩
  · have e : Real.log (Readings.Pamp (Q.x t) i / Q.c3S.Pamp (i.val + 1) (Q.c3S.tB (i.val + 1))) =
        Real.log (Readings.Pamp (Q.x t) i / Q.c3S.Pamp (i.val + 1) (Q.c3S.tIn (Q.n + 1))) +
          Real.log (Q.c3S.Pamp (i.val + 1) (Q.c3S.tIn (Q.n + 1)) / Q.c3S.Pamp (i.val + 1)
            (Q.c3S.tB (i.val + 1))) := by
      rw [Real.log_div (hP t ht).ne' hPtB.ne', Real.log_div (hP t ht).ne' hPtin.ne',
          Real.log_div hPtin.ne' hPtB.ne']
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : c3dLogPRate Q i * (t - Q.c3S.tIn (Q.n + 1)) ≤
        Q.L.kLogPRate * (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
          Q.c3S.sigma (i.val + 1)) *
          (t - Q.c3S.tIn (Q.n + 1)) :=
            mul_le_mul_of_nonneg_right (hlogdom i hi) (by linarith [ht.1])
    nlinarith [hlogdrift, hHlogP, h1]
  · intro hi1
    have hanch := InitGrowth.aratio_at_tIn H (i.val + 1) (by omega) (by omega)
    rw [hTol, hRate (i.val + 1) (by omega), Nat.add_sub_cancel, ← Q.x_tIn_Aamp] at hanch
    have hζ0 : Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i ≠ 0 :=
      RecoverG.Readings.zeta_ne_zero_of_lt _ _ i Q.c3_thNonneg.len (Q.hx'.mem _ htin i).2.1
    have hζt : Readings.zeta Q.Sn.P (Q.x t) i ≠ 0 :=
      RecoverG.Readings.zeta_ne_zero_of_lt _ _ i Q.c3_thNonneg.len (Q.hx'.mem t ht i).2.1
    set u := Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val *
      (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2)) with hu
    set D := Rρ i + c3dLogPRate Q i with hD
    set v := D * (t - Q.c3S.tIn (Q.n + 1)) with hv
    have htt : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
    have hD0 : 0 ≤ D := by rw [hD]; exact add_nonneg (hRρ0 i hi) hrate0
    have hv0 : 0 ≤ v := mul_nonneg hD0 htt
    rw [htB] at hanch
    have hkC : 0 ≤ Q.L.kClock := Q.hL.kClock_pos.le
    have hkA : 0 ≤ Q.L.kARate := Q.hL.kARate_pos.le
    have hkL : 0 ≤ Q.L.kLogPRate := Q.hL.kLogPRate_pos.le
    have hdomA := Q.hDom.kARate_dom
    have hdomH := Q.hDom.kAmpHold_dom2
    have hamp := Q.hsmall.ampHold_eps
    have hΔ0 : 0 ≤ Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2) := by
      rw [← htB]; exact sub_nonneg.mpr htBle
    have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (mul_nonneg (mul_nonneg hkA hsi) hσi.le) hΔ0
    have hsεi : Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) ≤ Q.epsS :=
      hsε (i.val + 1) (by omega) (by omega)
    have hsepi : Q.c3S.sigma i.val ≤ Q.epsS * Q.c3S.sigma (i.val + 1) := by grind
    set σ := Q.c3S.sigma i.val
    set σ' := Q.c3S.sigma (i.val + 1)
    set s := Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1)
    have hDle : D ≤ (Q.L.kRhoRate + Q.L.kLogPRate) * (σ * s) := by
      have h1 := hRρ i hi
      have hσs0 : 0 ≤ σ * s := mul_nonneg hσi.le hsi
      have h2 : c3dLogPRate Q i ≤ Q.L.kLogPRate * (σ * s) := by
        refine (hlogdom i hi).trans ?_
        have hq : σ ^ 2 * s / σ' ≤ σ * s := by
          rw [div_le_iff₀ hσ']
          have hσσ : σ ≤ σ' := hsepi.trans (mul_le_of_le_one_left hσ'.le (by linarith only [hε4]))
          have := mul_le_mul_of_nonneg_right hσσ hσs0
          linear_combination this
        exact mul_le_mul_of_nonneg_left hq hkL
      calc D = Rρ i + c3dLogPRate Q i := hD
        _ ≤ Q.L.kRhoRate * (σ * s) + Q.L.kLogPRate * (σ * s) := add_le_add h1 h2
        _ = _ := by ring
    have helt : (t - Q.c3S.tIn (i.val + 2)) * σ ≤ Q.W.CT :=
      (mul_le_mul_of_nonneg_right (by linarith only [ht.2]) hσi.le).trans (hel i hi)
    have hσs0 : 0 ≤ σ * s := mul_nonneg hσi.le hsi
    set K := Q.L.kARate * Q.W.CT * Q.epsS with hK
    have huv : u + 2 * v ≤ K := by
      have h1a : D * (t - Q.c3S.tIn (Q.n + 1)) ≤ (Q.L.kRhoRate + Q.L.kLogPRate) * (σ * s) *
          (t - Q.c3S.tIn (Q.n + 1)) :=
        mul_le_mul_of_nonneg_right hDle htt
      have h1b : 2 * (Q.L.kRhoRate + Q.L.kLogPRate) * (σ * s * (t - Q.c3S.tIn (Q.n + 1))) ≤
          Q.L.kARate * (σ * s * (t - Q.c3S.tIn (Q.n + 1))) :=
            mul_le_mul_of_nonneg_right hdomA (mul_nonneg hσs0 htt)
      have h1 : 2 * v ≤ Q.L.kARate * (σ * s * (t - Q.c3S.tIn (Q.n + 1))) := by
        rw [hv]; linear_combination 2 * h1a + h1b
      have h2 : u + Q.L.kARate * (σ * s * (t - Q.c3S.tIn (Q.n + 1))) =
          Q.L.kARate * (s * ((t - Q.c3S.tIn (i.val + 2)) * σ)) := by
        linarith
      have h3 : s * ((t - Q.c3S.tIn (i.val + 2)) * σ) ≤ Q.epsS * Q.W.CT := by
        have ht2 : 0 ≤ (t - Q.c3S.tIn (i.val + 2)) * σ := mul_nonneg (by linarith [ht.1]) hσi.le
        exact mul_le_mul hsεi helt ht2 hε0
      have h4 : Q.L.kARate * (s * ((t - Q.c3S.tIn (i.val + 2)) * σ)) ≤
          Q.L.kARate * (Q.epsS * Q.W.CT) := mul_le_mul_of_nonneg_left h3 hkA
      have h5 : Q.L.kARate * (Q.epsS * Q.W.CT) = K := by rw [hK]; ring
      linarith only [h1, h2, h4, h5]
    have hKle : K + Q.L.kClock * Q.epsS ≤ Q.L.kAmpHold * Q.epsS := by
      have := mul_le_mul_of_nonneg_right hdomH hε0
      rw [hK]; linear_combination this
    have hA4 : Q.L.kAmpHold * Q.epsS ≤ 1 / 4 := hamp.trans hε14
    obtain ⟨hbl, hbu⟩ := c3d_exp_budget hu0 hv0 huv hKle (mul_nonneg hkC hε0) hA4
    have hfl : 0 ≤ 1 - Q.L.kClock * Q.epsS - u := by linarith
    have hanch' : 1 - Q.L.kClock * Q.epsS - u ≤
        ampRatio Q.Sn.P (fun l : Fin (Q.n + 1) ↦ Q.c3S.sigma (l.val + 1))
          (Q.x (Q.c3S.tIn (Q.n + 1))) i ∧
        ampRatio Q.Sn.P (fun l : Fin (Q.n + 1) ↦ Q.c3S.sigma (l.val + 1))
          (Q.x (Q.c3S.tIn (Q.n + 1))) i ≤ 1 + u := by
      unfold ampRatio; rw [hu]; exact ⟨by linarith [hanch.1], by linarith [hanch.2]⟩
    have hw := CarriedDrift.c3_ampRatio_window Q.Sn.P (fun l : Fin (Q.n + 1) ↦
        Q.c3S.sigma (l.val + 1))
      (Q.x (Q.c3S.tIn (Q.n + 1))) (Q.x t) i hζ0 hζt (hP _ htin) (hP t ht) hanch' ?hfloor
      (hrho i hi t ht) hlogdrift0
    case hfloor => exact hfl
    have e : Rρ i * (t - Q.c3S.tIn (Q.n + 1)) + c3dLogPRate Q i * (t - Q.c3S.tIn (Q.n + 1)) =
        v := by rw [hv, hD]; ring
    rw [e] at hw
    unfold ampRatio at hw
    exact ⟨hbl.trans hw.1, hw.2.trans hbu⟩

end AFamily

open AffineCore.Protocol AffineCore.Skeleton.StageAux AffineCore.Skeleton.StageAux.CarriedDrift

/-- The rate cap of `log |ζ_i|`, the sum over `kk < i` of `2 CW σ_{kk+1}` times the tilt caps
between `kk` and `i`, is at most `kRhoRate s_{i+1} σ_i`, by `c3k_rho_dom5` and the domination of
`kRhoRate`. It supplies the rate hypothesis of `e_rho_family`. -/
theorem c3s_rho_dom {W : StageWindows} {L : StageLetters} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {n : ℕ} (hH : hypH W L P ε εs N1 k S (n + 1))
    (hsched : ScheduleFacts W P εs N1 k S.sigma) (hW : W.Valid) (hDom : L.Dominates W P)
    (hP : P.Admissible)
    (hεs : 0 < εs) (hsmall : SmallEnough W L P ε εs)
    (i : Fin (n + 1)) (hi : i.val + 1 ≤ n) :
    (∑ kk : Fin (n + 1), if kk < i then
        (1 : ℝ) * (2 * W.CW * S.sigma (kk.val + 1)) *
          (∑ l : Fin (n + 1), if kk < l ∧ l ≤ i then 2 * W.Cvth * S.sTilt P N1 k (l.val + 1) else 0)
      else 0) ≤
      L.kRhoRate * S.sTilt P N1 k (i.val + 1) * S.sigma i.val := by
  have hσi : 0 < S.sigma i.val := StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos
      hH _ (by omega)
  have hspos : 0 < S.sTilt P N1 k (i.val + 1) := by
    rcases Nat.lt_or_ge (i.val + 1) 2 with hlt | hge
    · rw [show i.val + 1 = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact hP.sStar_pos
    · exact (c3s_sTilt hH hsched (i.val + 1) hge (by omega)).1
  have hCW : 1 < W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  have hK : 0 ≤ W.CW * W.Cvth := mul_nonneg (by linarith) (by linarith [hW.Cvth_gt])
  calc _ ≤ 5 * (W.CW * W.Cvth) * (S.sigma i.val * S.sTilt P N1 k (i.val + 1)) :=
        c3k_rho_dom5 hH hsched hW hDom hP hεs hsmall i hi
    _ ≤ L.kRhoRate * (S.sigma i.val * S.sTilt P N1 k (i.val + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hDom.kRhoRate_dom, hK]) (mul_pos hσi hspos).le
    _ = L.kRhoRate * S.sTilt P N1 k (i.val + 1) * S.sigma i.val := by ring

section LogPDom

open BoxesGrowth

/-- A sum over `Fin (m + 1)` of `f l` guarded by `l < i` is the sum of `f` over `range i`. It
reindexes the older terms in `c3d_logPNum_le`. -/
theorem c3d_guard_sum_eq_range (m : ℕ) (f : ℕ → ℝ) (i : Fin (m + 1)) :
    (∑ l : Fin (m + 1), if l < i then f l.val else 0) = ∑ q ∈ Finset.range i.val, f q := by
  simp only [Fin.lt_def]; exact c3s_sum_guard_lt i.val i.isLt.le f

/-- The scales are nondecreasing: `σ_p ≤ σ_q` for `p ≤ q ≤ n`, by the separation `σ_{q-1} ≤ εs σ_q`.
It bounds the older scales by `σ_i` in `c3d_logPNum_le`. -/
private theorem c3d_sigma_mono (Q : RecCtx) (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ Q.n) :
    Q.c3S.sigma p ≤ Q.c3S.sigma q := by
  induction q, hpq using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih =>
    have h1 := ih (by omega)
    have h2 : Q.c3S.sigma (q + 1 - 1) ≤ Q.epsS * Q.c3S.sigma (q + 1) :=
      StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched (q + 1) (by omega) hq
    have hσ : 0 ≤ Q.c3S.sigma (q + 1) :=
      (StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH (q + 1) hq).le
    have hε1 : Q.epsS ≤ 1 := by linarith [Q.hsmall.epss_le_half]
    rw [Nat.add_sub_cancel] at h2
    nlinarith

/-- The rate scales up to stage `i` sum to at most `(1 + 2εs)` times the last one:
`Σ_{1 ≤ m ≤ i} σ_m s_{m+1} ≤ (1 + 2εs) σ_i s_{i+1}` for `1 ≤ i` and `i + 1 ≤ n`. It sums the older
terms in `c3d_logPNum_le`. -/
private theorem c3d_sigma_s_sum_le (Q : RecCtx) (i : ℕ) (hi1 : 1 ≤ i) (hi : i + 1 ≤ Q.n) :
    ∑ m ∈ Finset.Icc 1 i, Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) ≤
      (1 + 2 * Q.epsS) * (Q.c3S.sigma i * Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1)) := by
  have hε0 := Q.hεs.le
  have hεh := Q.hsmall.epss_le_half
  have hσi : 0 ≤ Q.c3S.sigma i :=
    (StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH i (by omega)).le
  have hsi : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1) :=
    (c3s_sTilt Q.hH Q.hsched (i + 1) (by omega) (by omega)).1.le
  have hsplit : ∑ m ∈ Finset.Icc 1 i, Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) =
      (∑ m ∈ Finset.Icc 1 (i - 1), Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1)) +
        Q.c3S.sigma i * Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1) := by
    have h : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by grind
    rw [h, Finset.sum_insert (by simp; omega), add_comm]
  rw [hsplit]
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · have : Finset.Icc 1 (i - 1) = ∅ := by
      ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty, zero_add]
    nlinarith [mul_nonneg hσi hsi]
  · have h1 : (1 - Q.epsS) * (∑ m ∈ Finset.Icc 1 (i + 1 - 2),
        Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1)) ≤
        Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1 - 1) * Q.c3S.sigma (i + 1 - 2) :=
          c3s_sum_sigma_s Q.hH Q.hsched (i + 1) (by omega) (by omega)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at h1
    have h2 : Q.c3S.sigma (i - 1) * Q.c3S.sTilt Q.P Q.N1 Q.k i ≤
        Q.epsS * (Q.c3S.sigma i * Q.c3S.sTilt Q.P Q.N1 Q.k (i + 1)) :=
      c3s_sigma_s_step Q.hH Q.hsched i hge (by omega)
    have hS0 : 0 ≤ ∑ m ∈ Finset.Icc 1 (i - 1), Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) :=
      Finset.sum_nonneg fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        exact mul_nonneg (StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH m (by omega)).le
          (c3s_sTilt Q.hH Q.hsched (m + 1) (by omega) (by omega)).1.le
    have h1' : ∑ m ∈ Finset.Icc 1 (i - 1), Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) ≤
        2 * (Q.c3S.sTilt Q.P Q.N1 Q.k i * Q.c3S.sigma (i - 1)) := by nlinarith
    nlinarith [mul_nonneg hσi hsi]

/-- The growth coefficient cap of a landed layer `i + 1 ≤ n` is at most `7 Cϑ σ_i² s_{i+1}`. -/
private theorem c3d_logPNum_le (Q : RecCtx) (i : Fin (Q.n + 1)) (hi : i.val + 1 ≤ Q.n) :
    c3dLogPNum Q i ≤ 7 * Q.W.Cvth *
      (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1)) := by
  have hε0 := Q.hεs.le
  have hε4 : Q.epsS ≤ 1 / 4 := StageAnalysis.OldStrainDriftStatement.c3s_epss_le Q.hsmall Q.hεle
  have he4 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCv : 1 < Q.W.Cvth := Q.hW.Cvth_gt
  have hσ : ∀ q : ℕ, q ≤ Q.n → 0 < Q.c3S.sigma q :=
    fun q hq ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH q hq
  have hσi : 0 < Q.c3S.sigma i.val := hσ i.val (by omega)
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q := by
    intro q h1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge hq).1.le
  have hsi1 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) := hs0 (i.val + 1) (by omega) (by omega)
  set Z := Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (sq_nonneg _) hsi1
  have hA0 : 0 ≤ Q.P.A0 := by linarith [Q.hP.one_le_A0]
  have htsb0 : ∀ kk : Fin (Q.n + 1), 0 ≤ RecCtx.eThetaCap Q kk i :=
    fun kk ↦ c3d_tsb_nonneg Q hs0 kk i
  have hnum : Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i) +
      (∑ l : Fin (Q.n + 1),
        if l < i then
        (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0) ≤
      7 * Q.W.Cvth * Z := by
    rcases Nat.eq_zero_or_pos i.val with hz | hpos
    · have hi0 : i = 0 := Fin.ext hz
      have htsb : RecCtx.eThetaCap Q 0 i = 0 := by
        unfold RecCtx.eThetaCap
        exact Finset.sum_eq_zero fun l _ ↦ by grind
      have hsum0 : (∑ l : Fin (Q.n + 1),
          if l < i then
          (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [ite_eq_right]; rw [hi0]; exact Fin.not_lt_zero l
      have hA0e : Q.P.A0 = Q.c3S.sigma 0 ^ 2 := by
        have h0 : Q.c3S.sigma 0 = Q.P.sigma0 := (HoldMassLetters.clockLaw_of_hypH Q.hH).1
        rw [h0]; unfold DesignParams.sigma0; rw [Real.sq_sqrt (by linarith [Q.hP.one_le_A0])]
      rw [htsb, hsum0, add_zero, add_zero, hA0e, hZ, hz]
      have hX : 0 ≤ Q.W.Cvth * (Q.c3S.sigma 0 ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (0 + 1)) := by
        rw [hz] at hsi1; exact mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hsi1)
      nlinarith [hX]
    · have hA0le : Q.P.A0 ≤ Q.epsS * Z := by
        have := c3s_A0_le Q.hH Q.hsched (i.val + 1) (by omega) (by omega)
        rwa [Nat.add_sub_cancel] at this
      have hbase : 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i ≤
          4 * Q.W.Cvth := by
        have ht : RecCtx.eThetaCap Q 0 i ≤
            2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (0 + 2)) := by
          unfold RecCtx.eThetaCap
          exact c3s_thetaCap_le Q.hH Q.hsched Q.hW 0 i (Fin.lt_def.2
            (by rw [Fin.val_zero]; exact hpos)) (by omega)
        have hs2 : Q.c3S.sTilt Q.P Q.N1 Q.k (0 + 2) ≤ Q.epsS :=
          (c3s_sTilt Q.hH Q.hsched (0 + 2) (by omega) (by omega)).2
        have hs1 : Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ 1 := by
          rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_lt_one.le
        have hB : (1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (0 + 2) ≤ 1 := by nlinarith
        have hC : 2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (0 + 2)) ≤
            2 * Q.W.Cvth * 1 :=
          mul_le_mul_of_nonneg_left hB (by linarith)
        have hD : 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ 2 * Q.W.Cvth * 1 :=
          mul_le_mul_of_nonneg_left hs1 (by linarith)
        linarith
      have hbase0 : 0 ≤ 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i :=
        add_nonneg (mul_nonneg (by linarith) (hs0 1 le_rfl (by omega))) (htsb0 0)
      have hb : Q.P.A0 * (2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k 1 + RecCtx.eThetaCap Q 0 i) ≤
          Q.W.Cvth * Z := by
        have h1 := mul_le_mul hA0le hbase hbase0 (mul_nonneg hε0 hZ0)
        have h2 : (Q.epsS * Z) * (4 * Q.W.Cvth) ≤ (1 / 4 * Z) * (4 * Q.W.Cvth) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε4 hZ0) (by linarith)
        linarith
      have hterm : ∀ l : Fin (Q.n + 1),
          (if l < i then
            (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0) ≤
          (if l < i then (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            (Q.c3S.sigma (l.val + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1 + 1)) else 0) := by
        intro l
        split_ifs with hl
        · have hlv : l.val + 1 ≤ i.val := Fin.lt_def.1 hl
          have ht : RecCtx.eThetaCap Q l i ≤
              2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 2)) := by
            unfold RecCtx.eThetaCap; exact c3s_thetaCap_le Q.hH Q.hsched Q.hW l i hl (by omega)
          have hσl : 0 ≤ Q.c3S.sigma (l.val + 1) := (hσ (l.val + 1) (by omega)).le
          have hmono := c3d_sigma_mono Q (l.val + 1) i.val hlv (by omega)
          calc (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i
              ≤ (3 / 2) * (Q.c3S.sigma (l.val + 1) * Q.c3S.sigma i.val) *
                  (2 * Q.W.Cvth * ((1 + Q.epsS) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 2))) := by
                apply mul_le_mul (mul_le_mul (by linarith) (by nlinarith)
                    (sq_nonneg _) (by norm_num)) ht (htsb0 l)
                exact mul_nonneg (by norm_num) (mul_nonneg hσl hσi.le)
            _ = (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
                  (Q.c3S.sigma (l.val + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1 + 1)) := by ring
        · exact le_rfl
      have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hterm l
      have hre : (∑ l : Fin (Q.n + 1),
          if l < i then (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            (Q.c3S.sigma (l.val + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1 + 1)) else 0) =
          (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            ∑ m ∈ Finset.Icc 1 i.val, Q.c3S.sigma m * Q.c3S.sTilt Q.P Q.N1 Q.k (m + 1) := by
        rw [c3d_guard_sum_eq_range Q.n (fun q ↦ (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            (Q.c3S.sigma (q + 1) * Q.c3S.sTilt Q.P Q.N1 Q.k (q + 1 + 1))) i, ← Finset.mul_sum]
        congr 1
        have h : Finset.Icc 1 i.val = (Finset.range i.val).map (addRightEmbedding 1) := by
          rw [Finset.range_eq_Ico, Finset.map_add_right_Ico]
          ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [h, Finset.sum_map]
        rfl
      rw [hre] at hsum
      have hgeo := c3d_sigma_s_sum_le Q i.val hpos (by omega)
      have hc0 : 0 ≤ 3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val := by positivity
      have hmain : (∑ l : Fin (Q.n + 1),
          if l < i then
          (1 + 2 * Q.eps) * Q.c3S.sigma (l.val + 1) ^ 2 * RecCtx.eThetaCap Q l i else 0) ≤
          (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            ((1 + 2 * Q.epsS) * (Q.c3S.sigma i.val * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1))) :=
        hsum.trans (mul_le_mul_of_nonneg_left hgeo hc0)
      have hmain' : (3 * Q.W.Cvth * (1 + Q.epsS) * Q.c3S.sigma i.val) *
            ((1 + 2 * Q.epsS) * (Q.c3S.sigma i.val * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1))) ≤
              6 * Q.W.Cvth * Z := by
        rw [hZ]
        have : (1 + Q.epsS) * (1 + 2 * Q.epsS) ≤ 2 := by nlinarith
        have hZ' : 0 ≤ Q.W.Cvth *
            (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1)) := by positivity
        nlinarith
      linarith
  unfold c3dLogPNum; rw [hZ] at hnum; exact hnum

/-- For a vorticity cap `2 C σ_{i+1}` with `C ≥ 1` and `2C + 30 C Cϑ ≤ kLogPRate`, the growth
coefficient cap times the vorticity cap over the gradient floor `(1 - 2ε) σ_{i+1}²` is at most
`kLogPRate σ_i² s_{i+1} / σ_{i+1}`. The older layers use it with `C = CW`, the layer below with
`C = CWall`. -/
theorem c3d_logPRate_le_of_cap (Q : RecCtx) (i : Fin (Q.n + 1)) (hi : i.val + 1 ≤ Q.n)
    (C : ℝ) (hC : 1 ≤ C)
    (hkL : 2 * C + 30 * C * Q.W.Cvth ≤ Q.L.kLogPRate) :
    c3dLogPNum Q i * (2 * C * Q.c3S.sigma (i.val + 1)) /
      ((1 - 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2) ≤
      Q.L.kLogPRate * (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
        Q.c3S.sigma (i.val + 1)) := by
  have he4 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hCv : 1 < Q.W.Cvth := Q.hW.Cvth_gt
  have hσ : ∀ q : ℕ, q ≤ Q.n → 0 < Q.c3S.sigma q :=
    fun q hq ↦ StageAnalysis.OldStrainDriftStatement.c3s_sigma_pos Q.hH q hq
  have hσi1 : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  have hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q := by
    intro q h1 hq
    rcases Nat.lt_or_ge q 2 with hlt | hge
    · rw [show q = 1 by omega, StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one];
          exact Q.hP.sStar_pos.le
    · exact (c3s_sTilt Q.hH Q.hsched q hge hq).1.le
  have hsi1 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) := hs0 (i.val + 1) (by omega) (by omega)
  set Z := Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg (sq_nonneg _) hsi1
  have hnum := c3d_logPNum_le Q i hi
  have hden : 0 < (1 - 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2 := by nlinarith
  rw [div_le_iff₀ hden]
  set Pq := Q.c3S.sigma (i.val + 1) * Z with hPq
  have hPq0 : 0 ≤ Pq := mul_nonneg hσi1.le hZ0
  have hA : c3dLogPNum Q i * (2 * C * Q.c3S.sigma (i.val + 1)) ≤ 14 * C * Q.W.Cvth * Pq := by
    have := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 2 * C * Q.c3S.sigma (i.val + 1))
    rw [hPq, hZ]; linarith [this]
  have hB : 15 * C * Q.W.Cvth ≤ (1 - 2 * Q.eps) * Q.L.kLogPRate := by
    have h0 : 0 ≤ 2 * C + 30 * C * Q.W.Cvth := by positivity
    nlinarith
  have hC' := mul_le_mul_of_nonneg_right hB hPq0
  have e : Q.L.kLogPRate * (Z / Q.c3S.sigma (i.val + 1)) *
      ((1 - 2 * Q.eps) * Q.c3S.sigma (i.val + 1) ^ 2) =
      (1 - 2 * Q.eps) * Q.L.kLogPRate * Pq := by grind
  rw [e]
  have hD : 0 ≤ C * Q.W.Cvth * Pq := by positivity
  linarith

/-- The rate cap `c3dLogPRate i` of a landed layer is at most `kLogPRate σ_i² s_{i+1} / σ_{i+1}`,
the log amplitude rate of (H). -/
theorem c3d_logPRate_le (Q : RecCtx) (i : Fin (Q.n + 1)) (hi : i.val + 1 ≤ Q.n) :
    c3dLogPRate Q i ≤
      Q.L.kLogPRate * (Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
        Q.c3S.sigma (i.val + 1)) := by
  have hCW : 1 ≤ Q.W.CW := by linarith [Q.hW.CW_gt, Q.hW.vbar_gt]
  have hkL : 2 * Q.W.CW + 30 * Q.W.CW * Q.W.Cvth ≤ Q.L.kLogPRate := by
    have h1 := Q.hDom.kLogPRate_dom
    have h2 := Q.hDom.kCalG_dom
    have h3 : 2 * Q.W.CW ≤ max (2 * Q.W.CW) (max (2 * Q.W.CWall) (Q.W.vbar + 3 / 2)) :=
      le_max_left _ _
    have h4 : 0 ≤ Q.L.kCalG := Q.hL.kCalG_pos.le
    nlinarith
  exact c3d_logPRate_le_of_cap Q i hi Q.W.CW hCW hkL

end LogPDom

open AffineCore.Protocol AffineCore.Protocol.StageSetup AffineCore.Skeleton.StageAux
  AffineCore.Skeleton.StageAux.BoxesGrowth AffineCore.Skeleton.StageAux.OldStrainState
  AffineCore.Skeleton.StageAux.CarriedDrift

/-- For `n ≥ 2` the gradient ratio `A / σ_1²` of the lowest layer stays within `kAmpHold εs` of `1`
along the curve, with the first stage gradient rate `kARate s_1 σ₀² / σ_1` of (H). -/
theorem c3d_A_layerOne (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ l : Fin (Q.n + 1), l.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x s) l 1)
    (h2 : 2 ≤ Q.n) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    1 - Q.L.kAmpHold * Q.epsS ≤ Readings.Aamp Q.Sn.P (Q.x t) 0 / Q.c3S.sigma 1 ^ 2 ∧
      Readings.Aamp Q.Sn.P (Q.x t) 0 / Q.c3S.sigma 1 ^ 2 ≤ 1 + Q.L.kAmpHold * Q.epsS := by
  have haRe :
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k) 1 =
      Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1 := by
    rfl
  obtain ⟨hTol, -, -⟩ := c3d_C_letters Q
  have haR : (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) 1 ≤
      Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) := by
        rw [haRe, mul_div_assoc]
  have H := Q.hHyp
  have hi : (0 : Fin (Q.n + 1)).val + 2 ≤ Q.n := by simp; omega
  have hε0 := Q.hεs.le
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσ0 : 0 < Q.c3S.sigma 0 := hσ 0 (by omega)
  have hσ1 : 0 < Q.c3S.sigma 1 := hσ 1 (by omega)
  have hs1 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1 := hs0 1 le_rfl (by omega)
  have hs1le : Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ 1 := by
    rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_lt_one.le
  have hsep1 : Q.c3S.sigma 0 ≤ Q.epsS * Q.c3S.sigma 1 := by
    have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched 1 le_rfl (by omega)
    rwa [Nat.sub_self] at this
  have hP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, 0 < Readings.Pamp (Q.x s) 0 :=
    fun s hs ↦ c3d_Pamp_pos_of Q hN hσ hs 0 hi
  have htB : Q.c3S.tB 1 = Q.c3S.tIn 2 := (H.times 1 le_rfl (by omega)).2.2.2
  have htBle : Q.c3S.tB 1 ≤ Q.c3S.tIn (Q.n + 1) := by
    rw [htB]; exact CloseCarry.tIn_le_tIn H 2 (Q.n + 1) (by omega) (by omega) le_rfl
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.htinc⟩
  have htt : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have hrate0 := c3d_logPRate_nonneg Q hσ hs0 0 hi
  have hlogdrift := c3d_logP_drift_of Q hN hσ hchart 0 hi ht
  have hlogdom := c3d_logPRate_le Q 0 (by simp; omega)
  simp only [Fin.val_zero, zero_add] at hlogdom
  have hrho := Q.d_rho_drift hsq hchart 0 (by simp; omega) ht
  rw [Q.d_rhoRate_zero, zero_mul] at hrho
  have hanch := InitGrowth.aratio_at_tIn H 1 le_rfl (by omega)
  rw [hTol, htB] at hanch
  have hx0A := Q.x_tIn_Aamp 0
  simp only [Fin.val_zero, zero_add] at hx0A
  rw [← hx0A] at hanch
  have hΔ0 : 0 ≤ Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn 2 := by linarith [htBle, htB]
  set u := Q.L.kARate * Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) *
    (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn 2) with hu
  have hu' : (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) 1 *
      (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn 2) ≤ u := by
        rw [hu]; exact mul_le_mul_of_nonneg_right haR hΔ0
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact mul_nonneg (mul_nonneg (mul_nonneg Q.hL.kARate_pos.le hs1)
      (div_nonneg (sq_nonneg _) hσ1.le)) hΔ0
  have hanch' : 1 - Q.L.kClock * Q.epsS - u ≤
      ampRatio Q.Sn.P (fun l : Fin (Q.n + 1) ↦ Q.c3S.sigma (l.val + 1))
        (Q.x (Q.c3S.tIn (Q.n + 1))) 0 ∧
      ampRatio Q.Sn.P (fun l : Fin (Q.n + 1) ↦ Q.c3S.sigma (l.val + 1)) (Q.x (Q.c3S.tIn (Q.n + 1)))
        0 ≤ 1 + u := by
    unfold ampRatio
    simp only [Fin.val_zero, zero_add]
    exact ⟨by linarith [hanch.1], by linarith [hanch.2]⟩
  have hkC : 0 ≤ Q.L.kClock := Q.hL.kClock_pos.le
  have hkA : 0 ≤ Q.L.kARate := Q.hL.kARate_pos.le
  have hdomA := Q.hDom.kARate_dom
  have hdomH := Q.hDom.kAmpHold_dom2
  have hkR : 0 ≤ Q.L.kRhoRate := Q.hL.kRhoRate_pos.le
  have hamp := Q.hsmall.ampHold_eps
  set v := c3dLogPRate Q 0 * (t - Q.c3S.tIn (Q.n + 1)) with hv
  have hv0 : 0 ≤ v := mul_nonneg hrate0 htt
  have hel : (Q.c - Q.c3S.tIn 2) * Q.c3S.sigma 0 ≤ Q.W.CT := by
    have h : Q.c - Q.c3S.tIn 2 ≤ Q.W.CT / Q.c3S.sigma (2 - 2) :=
      StageAnalysis.OldStrainDriftStatement.c3s_elapsed Q.hH Q.hsched Q.hW Q.hεs Q.hsmall Q.hεle
        Q.hlen 2
        le_rfl (by omega)
    rwa [show 2 - 2 = 0 by rfl, le_div_iff₀ hσ0] at h
  set K := Q.L.kARate * Q.W.CT * Q.epsS with hK
  set w := Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) with hw
  have hw0 : 0 ≤ w := mul_nonneg hs1 (div_nonneg (sq_nonneg _) hσ1.le)
  have h2v : 2 * v ≤ Q.L.kARate * w * (t - Q.c3S.tIn (Q.n + 1)) := by
    have h1 : c3dLogPRate Q 0 ≤ Q.L.kLogPRate * w :=
      hlogdom.trans (le_of_eq (by rw [hw]; ring))
    have h1' := mul_le_mul_of_nonneg_right h1 htt
    have h3 : 2 * Q.L.kLogPRate * (w * (t - Q.c3S.tIn (Q.n + 1))) ≤
        Q.L.kARate * (w * (t - Q.c3S.tIn (Q.n + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hw0 htt)
    rw [hv]; linear_combination 2 * h1' + h3
  have huv : u + 2 * v ≤ K := by
    have e1 : u + Q.L.kARate * w * (t - Q.c3S.tIn (Q.n + 1)) =
        Q.L.kARate * w * (t - Q.c3S.tIn 2) := by rw [hu, hw]; ring
    have hspan : w * (t - Q.c3S.tIn 2) ≤ Q.epsS * Q.W.CT := by
      have ht2 : 0 ≤ t - Q.c3S.tIn 2 := by linarith [ht.1, htBle, htB]
      have helt : (t - Q.c3S.tIn 2) * Q.c3S.sigma 0 ≤ Q.W.CT :=
        (mul_le_mul_of_nonneg_right (by linarith only [ht.2]) hσ0.le).trans hel
      have hq : Q.c3S.sigma 0 / Q.c3S.sigma 1 ≤ Q.epsS := by rw [div_le_iff₀ hσ1]; exact hsep1
      have hq0 : 0 ≤ Q.c3S.sigma 0 / Q.c3S.sigma 1 := div_nonneg hσ0.le hσ1.le
      have e2 : w * (t - Q.c3S.tIn 2) =
          Q.c3S.sTilt Q.P Q.N1 Q.k 1 *
          ((Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((t - Q.c3S.tIn 2) * Q.c3S.sigma 0)) := by
        ring
      rw [e2]
      have h4 : (Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((t - Q.c3S.tIn 2) * Q.c3S.sigma 0) ≤
          Q.epsS * Q.W.CT :=
        mul_le_mul hq helt (mul_nonneg ht2 hσ0.le) hε0
      calc Q.c3S.sTilt Q.P Q.N1 Q.k 1 * ((Q.c3S.sigma 0 / Q.c3S.sigma 1) *
          ((t - Q.c3S.tIn 2) * Q.c3S.sigma 0))
          ≤ 1 * (Q.epsS * Q.W.CT) :=
            mul_le_mul hs1le h4 (mul_nonneg hq0 (mul_nonneg ht2 hσ0.le)) zero_le_one
        _ = Q.epsS * Q.W.CT := one_mul _
    have h4 : Q.L.kARate * (w * (t - Q.c3S.tIn 2)) ≤ Q.L.kARate * (Q.epsS * Q.W.CT) :=
      mul_le_mul_of_nonneg_left hspan hkA
    have h5 : Q.L.kARate * (Q.epsS * Q.W.CT) = K := by rw [hK]; ring
    have e3 : Q.L.kARate * w * (t - Q.c3S.tIn 2) = Q.L.kARate * (w * (t - Q.c3S.tIn 2)) := by ring
    linarith only [h2v, e1, h4, h5, e3]
  have hKle : K + Q.L.kClock * Q.epsS ≤ Q.L.kAmpHold * Q.epsS := by
    have := mul_le_mul_of_nonneg_right hdomH hε0
    rw [hK]; linear_combination this
  have hA4 : Q.L.kAmpHold * Q.epsS ≤ 1 / 4 := hamp.trans hε14
  obtain ⟨hbl, hbu⟩ := c3d_exp_budget hu0 hv0 huv hKle (mul_nonneg hkC hε0) hA4
  have hfl : 0 ≤ 1 - Q.L.kClock * Q.epsS - u := by linarith
  have hζ0 : Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) 0 ≠ 0 :=
    RecoverG.Readings.zeta_ne_zero_of_lt _ _ 0 Q.c3_thNonneg.len (Q.hx'.mem _ htin 0).2.1
  have hζt : Readings.zeta Q.Sn.P (Q.x t) 0 ≠ 0 :=
    RecoverG.Readings.zeta_ne_zero_of_lt _ _ 0 Q.c3_thNonneg.len (Q.hx'.mem t ht 0).2.1
  have hw' := CarriedDrift.c3_ampRatio_window Q.Sn.P (fun l : Fin (Q.n + 1) ↦
      Q.c3S.sigma (l.val + 1))
    (Q.x (Q.c3S.tIn (Q.n + 1))) (Q.x t) 0 hζ0 hζt (hP _ htin) (hP t ht) hanch' hfl hrho hlogdrift
  rw [zero_add] at hw'
  unfold ampRatio at hw'
  simp only [Fin.val_zero, zero_add] at hw'
  exact ⟨hbl.trans hw'.1, hw'.2.trans hbu⟩

section ADrift

open BoxesGrowth GrowthRates

/-- Scalar step for the gradient drift: if `r = r₀ e^w` with `0 ≤ r₀ ≤ 5/4`, `|w| ≤ v ≤ 1/8` and
`(45/32) v ≤ b`, then `|r - r₀| ≤ b`. It turns the exponential form of `c3d_ratio_exp_of` into the
linear drift in `c3d_aDrift_of` and `c3p_aDrift`. -/
theorem c3d_ratio_drift_abs {r r0 w v b : ℝ} (hr : r = r0 * Real.exp w) (hr0 : 0 ≤ r0)
    (hr0' : r0 ≤ 5 / 4)
    (hw : |w| ≤ v) (hv : v ≤ 1 / 8) (hvb : 45 / 32 * v ≤ b) : |r - r0| ≤ b := by
  have hv0 : 0 ≤ v := (abs_nonneg _).trans hw
  have h1 : |Real.exp w - 1| ≤ v + v ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (show |w| ≤ 1 by linarith)
    have : |Real.exp w - 1| ≤ |Real.exp w - 1 - w| + |w| := by grind
    have hw2 : w ^ 2 ≤ v ^ 2 := by nlinarith [abs_nonneg w, sq_abs w]
    linarith
  have e : r - r0 = r0 * (Real.exp w - 1) := by rw [hr]; ring
  rw [e, abs_mul, abs_of_nonneg hr0]
  have h2 : v + v ^ 2 ≤ 9 / 8 * v := by nlinarith
  calc r0 * |Real.exp w - 1| ≤
        5 / 4 * (9 / 8 * v) := mul_le_mul hr0' (h1.trans h2) (abs_nonneg _) (by norm_num)
    _ ≤ b := by linarith

/-- The gradient ratio of layer `i` at time `t` is its planting value times `e^w`, with `|w|` at
most the sum of the drift rates of `log |ζ_i|` and of the log amplitude times `t - t_in(n + 1)`.
This holds because `A = N |ζ| (-Θ)`. -/
theorem c3d_ratio_exp_of (Q : RecCtx) (i : Fin (Q.n + 1)) {t : ℝ}
    (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c)
    (hPt : 0 < Readings.Pamp (Q.x t) i) (hP0 : 0 < Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) i)
    {Dρ Dp : ℝ}
    (hρ : |Readings.rho Q.Sn.P (Q.x t) i - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i| ≤
      Dρ * (t - Q.c3S.tIn (Q.n + 1)))
    (hp : |Real.log (Readings.Pamp (Q.x t) i / Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) i)| ≤
      Dp * (t - Q.c3S.tIn (Q.n + 1))) :
    ∃ w : ℝ, Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 =
        Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i / Q.c3S.sigma (i.val + 1) ^
          2 * Real.exp w ∧
      |w| ≤ (Dρ + Dp) * (t - Q.c3S.tIn (Q.n + 1)) := by
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.htinc⟩
  have hζ0 : Readings.zeta Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i ≠ 0 :=
    RecoverG.Readings.zeta_ne_zero_of_lt _ _ i Q.c3_thNonneg.len (Q.hx'.mem _ htin i).2.1
  have hζt : Readings.zeta Q.Sn.P (Q.x t) i ≠ 0 :=
    RecoverG.Readings.zeta_ne_zero_of_lt _ _ i Q.c3_thNonneg.len (Q.hx'.mem t ht i).2.1
  have h := CarriedDrift.c3_ampRatio_eq Q.Sn.P (fun l : Fin (Q.n + 1) ↦ Q.c3S.sigma (l.val + 1))
    (Q.x (Q.c3S.tIn (Q.n + 1))) (Q.x t) i hζ0 hζt hP0.ne'
  refine ⟨(Readings.rho Q.Sn.P (Q.x t) i - Readings.rho Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i) +
      Real.log (Readings.Pamp (Q.x t) i / Readings.Pamp (Q.x (Q.c3S.tIn (Q.n + 1))) i), ?_, ?_⟩
  · unfold ampRatio at h
    rw [Real.exp_add, Real.exp_log (div_pos hPt hP0), ← mul_assoc]
    exact h
  · exact (abs_add_le _ _).trans (by linarith)

/-- For an older layer `i + 2 ≤ n` the gradient rate of (H) has the form `kARate B` with `B ≥ 0`,
the drift rates `dRhoRate i + c3dLogPRate i` are at most `kARate B / 2`, and `B` times the time
`c - t_in(i + 2)` since the landing is at most `εs CT`. -/
private theorem c3d_aDrift_shape (Q : RecCtx) (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) :
    ∃ B : ℝ, 0 ≤ B ∧
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k)
        (i.val + 1) = Q.L.kARate * B ∧
      Q.dRhoRate i + c3dLogPRate Q i ≤ Q.L.kARate / 2 * B ∧
      B * (Q.c - Q.c3S.tIn (i.val + 2)) ≤ Q.epsS * Q.W.CT := by
  have H := Q.hHyp
  obtain ⟨-, hRate2, -⟩ := c3d_C_letters Q
  have hR1 := c3d_aRate_one Q
  have hε0 := Q.hεs.le
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε4 : Q.epsS ≤ 1 / 4 := Q.hsmall.epss_le_eps.trans hε14
  have hkL : 0 ≤ Q.L.kLogPRate := Q.hL.kLogPRate_pos.le
  have hkR : 0 ≤ Q.L.kRhoRate := Q.hL.kRhoRate_pos.le
  have hdomA := Q.hDom.kARate_dom
  have hσi : 0 < Q.c3S.sigma i.val := hσ i.val (by omega)
  have hσ' : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  have hsi : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) := hs0 (i.val + 1) (by omega) (by omega)
  have htB : Q.c3S.tB (i.val + 1) = Q.c3S.tIn (i.val + 2) :=
    (H.times (i.val + 1) (by omega) (by omega)).2.2.2
  have htBle : Q.c3S.tB (i.val + 1) ≤ Q.c3S.tIn (Q.n + 1) := by
    rw [htB]; exact CloseCarry.tIn_le_tIn H (i.val + 2) (Q.n + 1) (by omega) (by omega) le_rfl
  have htc : Q.c3S.tIn (Q.n + 1) ≤ Q.c := Q.htinc
  have hel : (Q.c - Q.c3S.tIn (i.val + 2)) * Q.c3S.sigma i.val ≤ Q.W.CT := by
    have h : Q.c - Q.c3S.tIn (i.val + 2) ≤ Q.W.CT / Q.c3S.sigma (i.val + 2 - 2) :=
      StageAnalysis.OldStrainDriftStatement.c3s_elapsed Q.hH Q.hsched Q.hW Q.hεs Q.hsmall Q.hεle
        Q.hlen
        (i.val + 2) (by omega) (by omega)
    rwa [show i.val + 2 - 2 = i.val by omega, le_div_iff₀ hσi] at h
  have hΔ0 : 0 ≤ Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2) := by linarith [htBle, htB]
  change ∃ B : ℝ, 0 ≤ B ∧ (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
      (Q.c3S.sTilt Q.P Q.N1 Q.k) (i.val + 1) = Q.L.kARate * B ∧ Q.dRhoRate i + c3dLogPRate Q i ≤
      Q.L.kARate / 2 * B ∧
      B * (Q.c - Q.c3S.tIn (i.val + 2)) ≤ Q.epsS * Q.W.CT
  rcases Nat.eq_zero_or_pos i.val with hz | hpos
  · have hi0 : i = 0 := Fin.ext hz
    refine ⟨Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1), ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg (hs0 1 le_rfl (by omega)) (div_nonneg (sq_nonneg _) (hσ 1 (by omega)).le)
    · rw [hz, zero_add, hR1]; ring
    · have h0 : Q.dRhoRate i = 0 := by rw [hi0]; exact Q.d_rhoRate_zero
      have hl := c3d_logPRate_le Q i (by omega)
      rw [hz, zero_add] at hl
      rw [h0, zero_add]
      have : Q.L.kLogPRate * (Q.c3S.sigma 0 ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k 1 / Q.c3S.sigma 1) =
          Q.L.kLogPRate * (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) := by
            ring
      rw [this] at hl
      have hw0 : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) :=
        mul_nonneg (hs0 1 le_rfl (by omega)) (div_nonneg (sq_nonneg _) (hσ 1 (by omega)).le)
      have h3 : Q.L.kLogPRate * (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) ≤
          Q.L.kARate / 2 * (Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hdomA, hkR]) hw0
      exact hl.trans h3
    · have hσ0 := hσ 0 (by omega)
      have hσ1 := hσ 1 (by omega)
      have hsep1 : Q.c3S.sigma 0 ≤ Q.epsS * Q.c3S.sigma 1 := by
        have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched 1
            le_rfl (by omega)
        rwa [Nat.sub_self] at this
      have hq : Q.c3S.sigma 0 / Q.c3S.sigma 1 ≤ Q.epsS := by rw [div_le_iff₀ hσ1]; exact hsep1
      have hq0 : 0 ≤ Q.c3S.sigma 0 / Q.c3S.sigma 1 := div_nonneg hσ0.le hσ1.le
      have hs1le : Q.c3S.sTilt Q.P Q.N1 Q.k 1 ≤ 1 := by
        rw [StageAnalysis.OldStrainDriftStatement.c3s_sTilt_one]; exact Q.hP.sStar_lt_one.le
      have hct : 0 ≤ Q.c - Q.c3S.tIn (i.val + 2) := by linarith [htc, hΔ0]
      rw [hz] at hel hct ⊢
      have e2 : Q.c3S.sTilt Q.P Q.N1 Q.k 1 * (Q.c3S.sigma 0 ^ 2 / Q.c3S.sigma 1) *
          (Q.c - Q.c3S.tIn (0 + 2)) =
          Q.c3S.sTilt Q.P Q.N1 Q.k 1 *
            ((Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((Q.c - Q.c3S.tIn (0 + 2)) * Q.c3S.sigma 0)) := by
        ring
      rw [e2]
      have h4 : (Q.c3S.sigma 0 / Q.c3S.sigma 1) * ((Q.c - Q.c3S.tIn (0 + 2)) * Q.c3S.sigma 0) ≤
          Q.epsS * Q.W.CT :=
        mul_le_mul hq hel (mul_nonneg hct hσ0.le) hε0
      calc Q.c3S.sTilt Q.P Q.N1 Q.k 1 * ((Q.c3S.sigma 0 / Q.c3S.sigma 1) *
          ((Q.c - Q.c3S.tIn (0 + 2)) * Q.c3S.sigma 0))
          ≤ 1 * (Q.epsS * Q.W.CT) :=
            mul_le_mul hs1le h4 (mul_nonneg hq0 (mul_nonneg hct hσ0.le)) zero_le_one
        _ = Q.epsS * Q.W.CT := one_mul _
  · refine ⟨Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val,
        mul_nonneg hsi hσi.le, ?_, ?_, ?_⟩
    · rw [hRate2 (i.val + 1) (by omega), Nat.add_sub_cancel]; ring
    · have h1 : Q.dRhoRate i ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) *
          Q.c3S.sigma i.val := by
        have h : (∑ kk : Fin (Q.n + 1), if kk < i then
            (1 : ℝ) * (2 * Q.W.CW * Q.c3S.sigma (kk.val + 1)) *
              (∑ l : Fin (Q.n + 1),
                if kk < l ∧ l ≤ i then 2 * Q.W.Cvth * Q.c3S.sTilt Q.P Q.N1 Q.k (l.val + 1) else 0)
            else 0) ≤ Q.L.kRhoRate * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val :=
          c3s_rho_dom Q.hH Q.hsched Q.hW Q.hDom Q.hP Q.hεs Q.hsmall i (by omega)
        exact h
      have h2 := c3d_logPRate_le Q i (by omega)
      have hsepi : Q.c3S.sigma i.val ≤ Q.epsS * Q.c3S.sigma (i.val + 1) := by
        have := StageAnalysis.OldStrainDriftStatement.c3s_sigma_sep Q.hH Q.hsched (i.val + 1)
            (by omega) (by omega)
        rwa [Nat.add_sub_cancel] at this
      have hq : Q.c3S.sigma i.val ^ 2 * Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) /
          Q.c3S.sigma (i.val + 1) ≤
          Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val := by
        rw [div_le_iff₀ hσ']
        have hσσ : Q.c3S.sigma i.val ≤ Q.c3S.sigma (i.val + 1) :=
          hsepi.trans (mul_le_of_le_one_left hσ'.le (by linarith only [hε4]))
        have := mul_le_mul_of_nonneg_right hσσ (mul_nonneg hσi.le hsi)
        linear_combination this
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hq hkL)
      have hX : 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val :=
        mul_nonneg hsi hσi.le
      have h3 : (Q.L.kRhoRate + Q.L.kLogPRate) *
          (Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val) ≤
          Q.L.kARate / 2 * (Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val) :=
        mul_le_mul_of_nonneg_right (by linarith only [hdomA]) hX
      linarith only [h1, h2', h3]
    · have hsεi : Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) ≤ Q.epsS :=
        (c3s_sTilt Q.hH Q.hsched (i.val + 1) (by omega) (by omega)).2
      have hct : 0 ≤ Q.c - Q.c3S.tIn (i.val + 2) := by linarith [htc, hΔ0]
      calc Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) * Q.c3S.sigma i.val * (Q.c - Q.c3S.tIn (i.val + 2))
          = Q.c3S.sTilt Q.P Q.N1 Q.k (i.val + 1) *
            ((Q.c - Q.c3S.tIn (i.val + 2)) * Q.c3S.sigma i.val) := by ring
        _ ≤ Q.epsS * Q.W.CT := mul_le_mul hsεi hel (mul_nonneg hct hσi.le) hε0

/-- The gradient clause of part (d) for an older layer `i + 2 ≤ n`: along the curve the gradient
ratio `A_i / σ_{i+1}²` differs from its landing value by at most the gradient rate of (H) times the
time since the landing. The drift before planting comes from (H), the drift after planting from
`c3d_ratio_exp_of` and `c3d_ratio_drift_abs` with the rates shaped by `c3d_aDrift_shape`. -/
theorem c3d_aDrift_of (Q : RecCtx) (hN : ∀ i : Fin (Q.n + 1), 0 < Q.Sn.P.Nlay i)
    (hσ : ∀ i : ℕ, i ≤ Q.n → 0 < Q.c3S.sigma i)
    (hs0 : ∀ q : ℕ, 1 ≤ q → q ≤ Q.n + 1 → 0 ≤ Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hsq : ∀ q : ℕ, 2 ≤ q → q ≤ Q.n → 0 < Q.c3S.sTilt Q.P Q.N1 Q.k q)
    (hchart : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, ∀ l : Fin (Q.n + 1), l.val + 1 ≤ Q.n →
      0 < Readings.zeta Q.Sn.P (Q.x s) l 1)
    (i : Fin (Q.n + 1)) (hi : i.val + 2 ≤ Q.n) {t : ℝ} (ht : t ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c) :
    |Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 -
        Q.c3S.Aamp Q.P Q.N1 (i.val + 1) (Q.c3S.tB (i.val + 1)) / Q.c3S.sigma (i.val + 1) ^ 2| ≤
      (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma
        (Q.c3S.sTilt Q.P Q.N1 Q.k) (i.val + 1) *
        (t - Q.c3S.tB (i.val + 1)) := by
  have H := Q.hHyp
  obtain ⟨hTol, _, -⟩ := c3d_C_letters Q
  have hε0 := Q.hεs.le
  have hε14 : Q.eps ≤ 1 / 4 := Q.hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hkC : 0 ≤ Q.L.kClock := Q.hL.kClock_pos.le
  have hkA : 0 ≤ Q.L.kARate := Q.hL.kARate_pos.le
  have hdomH := Q.hDom.kAmpHold_dom2
  have hamp := Q.hsmall.ampHold_eps
  have hσ' : 0 < Q.c3S.sigma (i.val + 1) := hσ (i.val + 1) (by omega)
  have hσ2 : 0 < Q.c3S.sigma (i.val + 1) ^ 2 := by positivity
  have htin : Q.c3S.tIn (Q.n + 1) ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c := ⟨le_rfl, Q.htinc⟩
  have htt : 0 ≤ t - Q.c3S.tIn (Q.n + 1) := by linarith [ht.1]
  have hP : ∀ s ∈ Icc (Q.c3S.tIn (Q.n + 1)) Q.c, 0 < Readings.Pamp (Q.x s) i :=
    fun s hs ↦ c3d_Pamp_pos_of Q hN hσ hs i hi
  have htB : Q.c3S.tB (i.val + 1) = Q.c3S.tIn (i.val + 2) :=
    (H.times (i.val + 1) (by omega) (by omega)).2.2.2
  have htBle : Q.c3S.tB (i.val + 1) ≤ Q.c3S.tIn (Q.n + 1) := by
    rw [htB]; exact CloseCarry.tIn_le_tIn H (i.val + 2) (Q.n + 1) (by omega) (by omega) le_rfl
  have hanch := InitGrowth.aratio_at_tIn H (i.val + 1) (by omega) (by omega)
  have hAold := H.Aratio_old (i.val + 1) (by omega) (by omega) (Q.c3S.tIn (Q.n + 1)) ⟨htBle, le_rfl⟩
  rw [hTol, ← Q.x_tIn_Aamp] at hanch
  rw [← Q.x_tIn_Aamp] at hAold
  set a := (HypConsts.ofLetters Q.W Q.L Q.P Q.epsS).aRate Q.c3S.sigma (Q.c3S.sTilt Q.P Q.N1 Q.k)
      (i.val + 1) with ha
  set r0 := Readings.Aamp Q.Sn.P (Q.x (Q.c3S.tIn (Q.n + 1))) i /
      Q.c3S.sigma (i.val + 1) ^ 2 with hr0
  have hrho := Q.d_rho_drift hsq hchart i (by omega) ht
  have hlogP := c3d_logP_drift_of Q hN hσ hchart i hi ht
  set D := Q.dRhoRate i + c3dLogPRate Q i with hD
  obtain ⟨w, hrw, hw⟩ := c3d_ratio_exp_of Q i ht (hP t ht) (hP _ htin) hrho hlogP
  rw [← hD] at hw
  obtain ⟨B, hB0, haB, hDB, hBel⟩ := c3d_aDrift_shape Q hσ hs0 i hi
  rw [← ha] at haB
  rw [← hD] at hDB
  have hK4 : Q.L.kARate * Q.W.CT * Q.epsS ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hdomH hε0
    have hcε := mul_nonneg hkC hε0
    have e : (Q.L.kClock + Q.L.kARate * Q.W.CT) * Q.epsS = Q.L.kClock * Q.epsS +
        Q.L.kARate * Q.W.CT * Q.epsS := by ring
    linarith only [h, hcε, hamp, hε14, e]
  set v := D * (t - Q.c3S.tIn (Q.n + 1)) with hv
  have hvle : v ≤ Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) := by
    rw [hv]; exact mul_le_mul_of_nonneg_right hDB htt
  have hBt : B * (t - Q.c3S.tIn (Q.n + 1)) ≤ Q.epsS * Q.W.CT := by
    refine le_trans ?_ hBel
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2, htBle, htB]) hB0
  have hv8 : v ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hBt (by linarith only [hkA] : 0 ≤ Q.L.kARate / 2)
    have e : Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) =
        Q.L.kARate / 2 * (B * (t - Q.c3S.tIn (Q.n + 1))) := by ring
    have e2 : Q.L.kARate / 2 * (Q.epsS * Q.W.CT) = (Q.L.kARate * Q.W.CT * Q.epsS) / 2 := by ring
    linarith only [hvle, h, e, e2, hK4]
  have hu : a * (Q.c3S.tIn (Q.n + 1) - Q.c3S.tB (i.val + 1)) ≤ 1 / 4 := by
    rw [haB, htB]
    have h1 : B * (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2)) ≤ Q.epsS * Q.W.CT :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith [ht.1, ht.2]) hB0) hBel
    have h2 := mul_le_mul_of_nonneg_left h1 hkA
    have e : Q.L.kARate * B * (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2)) =
        Q.L.kARate * (B * (Q.c3S.tIn (Q.n + 1) - Q.c3S.tIn (i.val + 2))) := by ring
    have e2 : Q.L.kARate * (Q.epsS * Q.W.CT) = Q.L.kARate * Q.W.CT * Q.epsS := by ring
    linarith only [h2, e, e2, hK4]
  have hr0' : r0 ≤ 5 / 4 := by linarith [hanch.2, hu]
  have hr00 : 0 ≤ r0 := by rw [hr0]; exact div_nonneg (by
    unfold Readings.Aamp
    exact mul_nonneg (mul_nonneg (hN i).le (norm_nonneg _)) (hP _ htin).le) hσ2.le
  have halong : |Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 - r0| ≤
      a * (t - Q.c3S.tIn (Q.n + 1)) := by
    refine c3d_ratio_drift_abs hrw hr00 hr0' hw hv8 ?_
    rw [haB]
    have h0 : 0 ≤ Q.L.kARate * B * (t - Q.c3S.tIn (Q.n + 1)) := mul_nonneg (mul_nonneg hkA hB0) htt
    have e : Q.L.kARate / 2 * B * (t - Q.c3S.tIn (Q.n + 1)) =
        (Q.L.kARate * B * (t - Q.c3S.tIn (Q.n + 1))) / 2 := by ring
    linarith only [hvle, h0, e]
  have e : Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 -
      Q.c3S.Aamp Q.P Q.N1 (i.val + 1) (Q.c3S.tB (i.val + 1)) / Q.c3S.sigma (i.val + 1) ^ 2 =
      (Readings.Aamp Q.Sn.P (Q.x t) i / Q.c3S.sigma (i.val + 1) ^ 2 - r0) +
        (r0 - Q.c3S.Aamp Q.P Q.N1 (i.val + 1) (Q.c3S.tB (i.val + 1)) /
          Q.c3S.sigma (i.val + 1) ^ 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : a * (t - Q.c3S.tIn (Q.n + 1)) + a * (Q.c3S.tIn (Q.n + 1) - Q.c3S.tB (i.val + 1)) =
      a * (t - Q.c3S.tB (i.val + 1)) := by ring
  linarith [halong, hAold]

end ADrift

end OldStrainDriftAlongStatement
end AffineCore.StageAnalysis
end
