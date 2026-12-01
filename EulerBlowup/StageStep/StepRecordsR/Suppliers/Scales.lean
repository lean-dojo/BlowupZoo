/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.StageStep.StepRecordsR.Suppliers.AngleFloors

/-!
# Scales and margins of a ring stage

We check the scales of the step facts from the construction: the support scales of the landed layers
and of the child are at most `R₀/2` (`sfR_adapt_aux_T2_prefix`, `sfR_adapt_aux_T2_child`), the
nodes stay near the centre (`sfR_adapt_aux_drel`, `sfR_adapt_aux_relSmall`), the slow rate lies
between `sfRVarpiLo` and `sfRVarpiHi` (`stepFactsR_suppliers_aux_varpi`), and the angles satisfy
their thresholds. The node offsets fit under both margins of the step facts
(`stepFactsR_suppliers_aux_rho_compare`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution
section Chain

open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Support scale of a landed layer from the gauge growth between layers:
`2 (10/ψ) N_m^(-2β_m) ≤ R₀/2`. -/
private theorem sfR_adapt_aux_T2_built {Nm Np βm βp Pm Pp ψ R₀ : ℝ} (hNm : 1 < Nm) (hNp : 1 < Np)
    (hβm : 0 < βm) (hβp : 0 < βp)
    (hPm : 1 ≤ Pm) (hPp : 1 ≤ Pp) (hR₀ : 1 ≤ R₀) (hψ : 0 < ψ)
    (hfloor : Np ^ (-(βp / 2)) ≤ ψ * Pp)
    (habsp : Np ^ (-βp) * Pp ≤ 1e-6) (habsm : Nm ^ (-βm) * Pm ≤ 1e-6)
    (hPm12 : Real.log Nm ^ (12 : ℝ) ≤ Pm)
    (hgauge : Np ≤ (Real.log Nm / (2 * βm)) ^ (4 / βp)) :
    2 * (10 / ψ) * Nm ^ (-(2 * βm)) ≤ R₀ / 2 := by
  have hNm0 : 0 < Nm := by linarith
  have hNp0 : 0 < Np := by linarith
  have hlogm : 0 < Real.log Nm := Real.log_pos hNm
  obtain ⟨hNβm, hβlm⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hNm hPm habsm
  obtain ⟨hNβp, -⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hNp hPp habsp
  have hNpb : 0 < Np ^ βp := Real.rpow_pos_of_pos hNp0 _
  have hPple : Pp ≤ 1e-6 * Np ^ βp := by
    have e : Np ^ (-βp) = (Np ^ βp)⁻¹ := Real.rpow_neg hNp0.le βp
    rw [e, inv_mul_eq_div, div_le_iff₀ hNpb] at habsp; linarith
  have hhalf : 0 < Np ^ (βp / 2) := Real.rpow_pos_of_pos hNp0 _
  have hinvψ : 1 / ψ ≤ Np ^ (βp / 2) * Pp := by
    rw [div_le_iff₀ hψ]
    have e : Np ^ (-(βp / 2)) * Np ^ (βp / 2) = 1 := by rw [← Real.rpow_add hNp0]; simp
    calc 1 = Np ^ (-(βp / 2)) * Np ^ (βp / 2) := e.symm
      _ ≤ ψ * Pp * Np ^ (βp / 2) := mul_le_mul_of_nonneg_right hfloor hhalf.le
      _ = Np ^ (βp / 2) * Pp * ψ := by ring
  have hinvψ2 : 1 / ψ ≤ 1e-6 * Np ^ (3 * βp / 2) := by
    have e : Np ^ (3 * βp / 2) = Np ^ (βp / 2) * Np ^ βp := by
      rw [← Real.rpow_add hNp0]; congr 1; ring
    rw [e]
    calc 1 / ψ ≤ Np ^ (βp / 2) * Pp := hinvψ
      _ ≤ Np ^ (βp / 2) * (1e-6 * Np ^ βp) := mul_le_mul_of_nonneg_left hPple hhalf.le
      _ = _ := by ring
  have hx0 : 0 ≤ Real.log Nm / (2 * βm) := by positivity
  have hNp32 : Np ^ (3 * βp / 2) ≤ (Real.log Nm / (2 * βm)) ^ (6 : ℝ) := by
    calc Np ^ (3 * βp / 2) ≤ ((Real.log Nm / (2 * βm)) ^ (4 / βp)) ^ (3 * βp / 2) :=
          Real.rpow_le_rpow hNp0.le hgauge (by positivity)
      _ = (Real.log Nm / (2 * βm)) ^ (6 : ℝ) := by
        rw [← Real.rpow_mul hx0]; congr 1; field_simp; ring
  have hβinv : 1 / (2 * βm) ≤ Real.log Nm / 24 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq : Real.log Nm / (2 * βm) ≤ Real.log Nm ^ (2 : ℝ) := by
    have : Real.log Nm / (2 * βm) = Real.log Nm * (1 / (2 * βm)) := by ring
    rw [this, show Real.log Nm ^ (2 : ℝ) = Real.log Nm * Real.log Nm by rw [Real.rpow_two, sq]]
    have h27 : Real.log Nm / 24 ≤ Real.log Nm := by linarith
    exact mul_le_mul_of_nonneg_left (hβinv.trans h27) hlogm.le
  have h12 : (Real.log Nm / (2 * βm)) ^ (6 : ℝ) ≤ Real.log Nm ^ (12 : ℝ) := by
    calc (Real.log Nm / (2 * βm)) ^ (6 : ℝ) ≤
          (Real.log Nm ^ (2 : ℝ)) ^ (6 : ℝ) := Real.rpow_le_rpow hx0 hq (by norm_num)
      _ = Real.log Nm ^ (12 : ℝ) := by rw [← Real.rpow_mul hlogm.le]; norm_num
  have hN2 : Nm ^ (-(2 * βm)) ≤ Nm ^ (-βm) := Real.rpow_le_rpow_of_exponent_le hNm.le (by linarith)
  have hN2pos : 0 ≤ Nm ^ (-(2 * βm)) := Real.rpow_nonneg hNm0.le _
  calc 2 * (10 / ψ) * Nm ^ (-(2 * βm)) = 20 * (1 / ψ) * Nm ^ (-(2 * βm)) := by ring
    _ ≤ 20 * (1e-6 * Pm) * Nm ^ (-βm) := mul_le_mul (by nlinarith) hN2 hN2pos (by positivity)
    _ = 2e-5 * (Nm ^ (-βm) * Pm) := by ring
    _ ≤ 2e-5 * 1e-6 := by nlinarith
    _ ≤ R₀ / 2 := by linarith

set_option maxHeartbeats 800000 in
-- 206146 heartbeats: 7 `nlinarith`, 9 `positivity`, 9 `norm_num`; 81-line proof, 9-line statement
/-- Support scale of the child layer: `2 (10/ψ) ℓ ≤ R₀/2`, from the frequency gauges of layer
`k`. -/
theorem sfR_adapt_aux_T2_child {Nk Np βk βp Pk Fk ψ ell R₀ : ℝ}
    (hNk : 1 < Nk) (hNp : 1 < Np)
    (hβk : 0 < βk) (hβp : 0 < βp)
    (hPk : 1 ≤ Pk) (hR₀ : 1 ≤ R₀) (hψ : 0 < ψ) (hFk : 0 < Fk) (hell0 : 0 ≤ ell)
    (hψfl : 52 * (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ) ≤ ψ)
    (hFkfl : 1e6 * Np ^ (-(3 * βp / 2)) ≤ Fk)
    (hgauge : Np ≤ (Real.log Nk / (2 * βk)) ^ (4 / βp)) (hell : ell ≤ Nk ^ (-(2 * βk)))
    (habsk : Nk ^ (-βk) * Pk ≤ 1e-6) (hPk12 : Real.log Nk ^ (12 : ℝ) ≤ Pk) :
    2 * (10 / ψ) * ell ≤ R₀ / 2 := by
  have hNk0 : 0 < Nk := by linarith
  have hNp0 : 0 < Np := by linarith
  have hlogk : 0 < Real.log Nk := Real.log_pos hNk
  obtain ⟨-, hβlk⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hNk hPk habsk
  have hNkb : 0 < Nk ^ βk := Real.rpow_pos_of_pos hNk0 _
  have hx0 : 0 ≤ Real.log Nk / (2 * βk) := by positivity
  have hNp32 : Np ^ (3 * βp / 2) ≤ (Real.log Nk / (2 * βk)) ^ (6 : ℝ) := by
    calc Np ^ (3 * βp / 2) ≤ ((Real.log Nk / (2 * βk)) ^ (4 / βp)) ^ (3 * βp / 2) :=
          Real.rpow_le_rpow hNp0.le hgauge (by positivity)
      _ = (Real.log Nk / (2 * βk)) ^ (6 : ℝ) := by
        rw [← Real.rpow_mul hx0]; congr 1; field_simp; ring
  have hq : Real.log Nk / (2 * βk) ≤ Real.log Nk ^ (2 : ℝ) := by
    have hβinv : 1 / (2 * βk) ≤ Real.log Nk / 24 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have : Real.log Nk / (2 * βk) = Real.log Nk * (1 / (2 * βk)) := by ring
    rw [this, show Real.log Nk ^ (2 : ℝ) = Real.log Nk * Real.log Nk by rw [Real.rpow_two, sq]]
    have h27 : Real.log Nk / 24 ≤ Real.log Nk := by rw [div_le_iff₀ (by norm_num)]; nlinarith
    exact mul_le_mul_of_nonneg_left (hβinv.trans h27) hlogk.le
  have h12 : (Real.log Nk / (2 * βk)) ^ (6 : ℝ) ≤ Real.log Nk ^ (12 : ℝ) := by
    calc (Real.log Nk / (2 * βk)) ^ (6 : ℝ) ≤
          (Real.log Nk ^ (2 : ℝ)) ^ (6 : ℝ) := Real.rpow_le_rpow hx0 hq (by norm_num)
      _ = Real.log Nk ^ (12 : ℝ) := by rw [← Real.rpow_mul hlogk.le]; norm_num
  have hNpP : Np ^ (3 * βp / 2) ≤ Pk := hNp32.trans (h12.trans hPk12)
  have hNp32pos : 0 < Np ^ (3 * βp / 2) := Real.rpow_pos_of_pos hNp0 _
  have hinvF : 1 / Fk ≤ 1e-6 * Pk := by
    have e : Np ^ (-(3 * βp / 2)) = (Np ^ (3 * βp / 2))⁻¹ := Real.rpow_neg hNp0.le _
    rw [e] at hFkfl
    rw [div_le_iff₀ hFk]
    have : 1e6 * (Np ^ (3 * βp / 2))⁻¹ * Np ^ (3 * βp / 2) = 1e6 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hFkfl hNp32pos.le]
  have hψ2 : 2704 * (Fk / (182.4 * Nk ^ βk)) ≤ ψ ^ 2 := by
    have h0 : 0 ≤ 52 * (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ) := by positivity
    have := mul_self_le_mul_self h0 hψfl
    have e : (52 * (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ)) *
        (52 * (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ)) = 2704 * (Fk / (182.4 * Nk ^ βk)) := by
      have e2 : (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ) * (Fk / (182.4 * Nk ^ βk)) ^ (1 / 2 : ℝ) =
          Fk / (182.4 * Nk ^ βk) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      nlinarith [e2]
    nlinarith [e, sq ψ]
  have hinvψ2 : (1 / ψ) ^ 2 ≤ 1.824e-4 / 2704 * (Nk ^ βk * Pk) := by
    have hψ2' : ψ ^ 2 ≥ 2704 * Fk / (182.4 * Nk ^ βk) := by rw [mul_div_assoc]; exact hψ2
    rw [one_div, inv_pow, ← one_div, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ 1e-6 * Pk * Fk := by
      have := hinvF; rw [div_le_iff₀ hFk] at this; linarith
    calc (1 : ℝ) ≤ 1e-6 * Pk * Fk := h1
      _ = 1.824e-4 / 2704 * (Nk ^ βk * Pk) * (2704 * Fk / (182.4 * Nk ^ βk)) := by field_simp; ring
      _ ≤ 1.824e-4 / 2704 * (Nk ^ βk * Pk) * ψ ^ 2 := mul_le_mul_of_nonneg_left hψ2' (by positivity)
  have hell2 : ell ^ 2 ≤ Nk ^ (-(4 * βk)) := by
    have := mul_self_le_mul_self hell0 hell
    rw [← sq, ← sq] at this
    calc ell ^ 2 ≤ (Nk ^ (-(2 * βk))) ^ 2 := this
      _ = Nk ^ (-(4 * βk)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNk0.le]; congr 1; push_cast; ring
  have hN3 : Nk ^ (-(4 * βk)) * Nk ^ βk = Nk ^ (-(3 * βk)) := by
    rw [← Real.rpow_add hNk0]; congr 1; ring
  have hN3le : Nk ^ (-(3 * βk)) ≤ Nk ^ (-βk) * Nk ^ (-βk) := by
    rw [← Real.rpow_add hNk0]; exact Real.rpow_le_rpow_of_exponent_le hNk.le (by linarith)
  have hNβinv : Nk ^ (-βk) ≤ 1e-6 := by
    have : Nk ^ (-βk) ≤ Nk ^ (-βk) * Pk := le_mul_of_one_le_right (Real.rpow_nonneg hNk0.le _) hPk
    exact this.trans habsk
  have hsqbound : (2 * (10 / ψ) * ell) ^ 2 ≤ 1e-12 := by
    have e : (2 * (10 / ψ) * ell) ^ 2 = 400 * (1 / ψ) ^ 2 * ell ^ 2 := by ring
    rw [e]
    calc 400 * (1 / ψ) ^ 2 * ell ^ 2 ≤ 400 * (1.824e-4 / 2704 * (Nk ^ βk * Pk)) *
          Nk ^ (-(4 * βk)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinvψ2 (by norm_num)) hell2 (sq_nonneg _)
            (by positivity)
      _ = 400 * (1.824e-4 / 2704) * (Nk ^ (-(3 * βk)) * Pk) := by rw [← hN3]; ring
      _ ≤ 400 * (1.824e-4 / 2704) * (Nk ^ (-βk) * (Nk ^ (-βk) * Pk)) := by
          have h1 := mul_le_mul_of_nonneg_right hN3le (by linarith : (0 : ℝ) ≤ Pk)
          have e : Nk ^ (-βk) * Nk ^ (-βk) * Pk = Nk ^ (-βk) * (Nk ^ (-βk) * Pk) := by ring
          rw [← e]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 400 * (1.824e-4 / 2704) * (1e-6 * 1e-6) := by
          have h2 : Nk ^ (-βk) * (Nk ^ (-βk) * Pk) ≤ 1e-6 * 1e-6 :=
            mul_le_mul hNβinv habsk (by positivity) (by norm_num)
          nlinarith
      _ ≤ 1e-12 := by norm_num
  have hle1 : 2 * (10 / ψ) * ell ≤ 1e-6 := by nlinarith [sq_nonneg (2 * (10 / ψ) * ell - 1e-6)]
  linarith

/-- The base conditions give `ψ₀(1) ≥ 6·10⁻³`. -/
theorem sfR_adapt_aux_psi01 {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {b : RingBaseParams g}
    (hB : T.BaseOKRing Cn b) :
    (6e-3 : ℝ) ≤ T.pl.psi0 1 := by
  have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    rw [hB.steer1, hB.units1, hB.normalisation]
  rw [hψ]
  have hs : Real.sqrt 2 ≤ 1.415 := by cega
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hθ : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ hs0]; nlinarith
  have hcube : (1 / 46.5 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
  calc (6e-3 : ℝ) ≤ 0.318 * (1 / 46.5) := by norm_num
    _ ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      mul_le_mul hθ hcube (by norm_num) (by positivity)

/-- Support scale of the first layer: `2 (10/ψ) N^(-2β) ≤ R₀/2` for `ψ ≥ 6·10⁻³` and `R₀ ≥ 1`. -/
private theorem sfR_adapt_aux_T2_one {N β P ψ R₀ : ℝ} (hN : 1 < N) (hβ : 0 < β)
    (hP : 1 ≤ P) (hR₀ : 1 ≤ R₀)
    (hψ : (6e-3 : ℝ) ≤ ψ)
    (habs : N ^ (-β) * P ≤ 1e-6) : 2 * (10 / ψ) * N ^ (-(2 * β)) ≤ R₀ / 2 := by
  have hN0 : 0 < N := by linarith
  have hNβinv : N ^ (-β) ≤ 1e-6 :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hN0.le _) hP).trans habs
  have hN2 : N ^ (-(2 * β)) ≤ N ^ (-β) := Real.rpow_le_rpow_of_exponent_le hN.le (by linarith)
  have hinv : 10 / ψ ≤ 10 / 6e-3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hψ
  calc 2 * (10 / ψ) * N ^ (-(2 * β)) ≤ 2 * (10 / 6e-3) * 1e-6 :=
        mul_le_mul (by nlinarith) (hN2.trans hNβinv) (Real.rpow_nonneg hN0.le _) (by positivity)
    _ ≤ R₀ / 2 := by norm_num; linarith

/-- Every landed layer `1 ≤ m ≤ k` has support scale `2 γ*_m ℓ_m ≤ R₀/2`. -/
theorem sfR_adapt_aux_T2_prefix (pde : PDEIface g κc Pr) (K : KOp)
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) :
    ∀ m, 1 ≤ m → m ≤ k → 2 * (T.pl.P m).gammaStar * (T.pl.P m).ell ≤ g.R₀ / 2 := by
  intro m hm1 hmk
  have hSR := hD.state.1
  have hR₀ : 1 ≤ g.R₀ := g.one_le_R₀
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hN1 : ∀ j, 1 ≤ j → j ≤ k → 1 < T.pl.N j := fun j hj1 hjk ↦ by
    have h4 := hlogN4 j hj1 hjk
    by_contra h; push Not at h
    have : Real.log (T.pl.N j) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le h
    linarith
  have hβm : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβm' : (T.pl.P m).β ≤ 1 / 80 := (hSR.beta_dyadic m m hm1 le_rfl hmk).2.1
  have habsm := ((hD.absRing m hm1 hmk).1).abs5R_drift.2.2.2
  have hCr12 : (12 : ℝ) ≤ Cr (T.pl.P m).β := by
    have h := hD.cg _ hβm hβm'
    have : (8 : ℝ) / (T.pl.P m).β ≥ 8 / (1 / 80) := div_le_div_of_nonneg_left (by norm_num) hβm hβm'
    linarith
  have hlog1 : 1 ≤ Real.log (T.pl.N m) := by linarith [hlogN4 m hm1 hmk]
  have hPm1 : 1 ≤ T.pl.gaugeJ Cr m := by
    unfold Tower.TowerData.gaugeJ; exact Real.one_le_rpow hlog1 (by linarith)
  have hPm12 : Real.log (T.pl.N m) ^ (12 : ℝ) ≤ T.pl.gaugeJ Cr m := by
    unfold Tower.TowerData.gaugeJ; exact Real.rpow_le_rpow_of_exponent_le hlog1 hCr12
  have hγ : (T.pl.P m).gammaStar = 10 / T.pl.psi0 m := rfl
  have hℓ : (T.pl.P m).ell = T.pl.N m ^ (-(2 * (T.pl.P m).β)) := by unfold LayerParams.ell; rw [hNm]
  rw [show 2 * (T.pl.P m).gammaStar * (T.pl.P m).ell =
      2 * (10 / T.pl.psi0 m) * T.pl.N m ^ (-(2 * (T.pl.P m).β)) by rw [hγ, hℓ]]
  have habsm' : T.pl.N m ^ (-(T.pl.P m).β) * T.pl.gaugeJ Cr m ≤ 1e-6 := habsm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm : m = 1 := by omega
    subst hm
    exact sfR_adapt_aux_T2_one (hN1 1 le_rfl hmk) hβm hPm1 hR₀ (sfR_adapt_aux_psi01 hD.base) habsm'
  · have hp1 : 1 ≤ m - 1 := by omega
    have hpk : m - 1 ≤ k := by omega
    have hβp : 0 < (T.pl.P (m - 1)).β := (T.pl.P (m - 1)).β_pos
    have hfloor := hD.psi0Floor (m - 1) hp1 (by omega)
    rw [show m - 1 + 1 = m by omega] at hfloor
    have habsp : T.pl.N (m - 1) ^ (-(T.pl.P (m - 1)).β) * T.pl.gaugeJ Cn (m - 1) ≤ 1e-6 :=
      ((hD.absRing (m - 1) hp1 hpk).2.1).abs5R_drift.2.2.2
    have hPp1 : 1 ≤ T.pl.gaugeJ Cn (m - 1) := by
      unfold Tower.TowerData.gaugeJ
      refine Real.one_le_rpow (by linarith [hlogN4 (m - 1) hp1 hpk]) ?_
      have := hD.cg _ hβp (hSR.beta_dyadic (m-1) (m-1) hp1 le_rfl hpk).2.1
      have := hD.cn (T.pl.P (m - 1)).β
      have : (0 : ℝ) < 8 / (T.pl.P (m - 1)).β := by positivity
      linarith
    have hgauge := (hSR.S7_gauge (m - 1) hp1 (by omega)).2.1
    rw [show m - 1 + 1 = m by omega] at hgauge
    have hψ : 0 < T.pl.psi0 m := sfR_book_aux_psi0_prefix_pos hSR hD.kpos m hm1 hmk
    have hfloor' : T.pl.N (m - 1) ^ (-((T.pl.P (m - 1)).β / 2)) ≤
        T.pl.psi0 m * T.pl.gaugeJ Cn (m - 1) := by
      grind
    exact sfR_adapt_aux_T2_built (hN1 m hm1 hmk) (hN1 (m - 1) hp1 hpk) hβm hβp hPm1 hPp1 hR₀ hψ
        hfloor' habsp habsm' hPm12 hgauge

/-- The support of the child layer is at most `N_k^(-2β_k)` when `log N_{k+1} ≥ 2 log N_k` and
`β_{k+1}` is `β_k` or `β_k/2`. -/
theorem sfR_adapt_aux_ell_next {T : TowerData g κc Pr} {k : ℕ} (pn : LayerParams)
    (hlogk : 1 ≤ Real.log (T.pl.N k))
    (hlam2 : 2 * Real.log (T.pl.N k) ≤ Real.log pn.N)
    (hβ : pn.β = (T.pl.P k).β ∨ pn.β = (T.pl.P k).β / 2) :
    pn.ell ≤ T.pl.N k ^ (-(2 * (T.pl.P k).β)) := by
  have hNk : 0 < T.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
  have hNk1 : 1 ≤ T.pl.N k := by
    by_contra h; push Not at h
    have := Real.log_nonpos hNk.le h.le; linarith
  have hsq : T.pl.N k ^ 2 ≤ pn.N := sfR_adapt_aux_N_sq pn hlam2
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβ2 : (T.pl.P k).β ≤ 2 * pn.β := by rcases hβ with h | h <;> rw [h] <;> linarith
  have hpnβ : 0 < pn.β := by rcases hβ with h | h <;> rw [h] <;> positivity
  unfold LayerParams.ell
  calc pn.N ^ (-(2 * pn.β)) ≤ (T.pl.N k ^ 2) ^ (-(2 * pn.β)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    _ = T.pl.N k ^ (-(4 * pn.β)) := by cas
    _ ≤ T.pl.N k ^ (-(2 * (T.pl.P k).β)) := Real.rpow_le_rpow_of_exponent_le hNk1 (by linarith)

/-- A run that has not landed by `t₁` satisfies `slow(t₁) ≤ sv + D + 1/20` for every crossing
`sv`. -/
theorem sfR_adapt_aux_budget {T' : TowerData g κc Pr} {k : ℕ}
    (c : Tower.ControlMember Tower.flatScheme) {t₁ : ℝ}
    (hϖ : 0 ≤ T'.pl.varpiS k) (hnl : Evolution.NotLandedBefore T' k c t₁) :
    ∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.slow k t₁ ≤ sv + c.D + 1 / 20 := by
  intro sv hsv
  have h := hnl sv hsv
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hD0 : 0 ≤ c.D := by have := c.lo; simp only [Tower.flatScheme] at this; linarith
  rcases hϖ.eq_or_lt with h0 | hpos
  · rw [hslow_eq, ← h0, zero_mul]; linarith [hsv.1]
  · have e : T'.pl.varpiS k * (T'.pl.ofSlow k (sv + c.D) - T'.pl.manStart (k + 1)) = sv + c.D := by
      unfold Tower.TowerData.ofSlow; field_simp; ring
    have hle : T'.pl.varpiS k * (t₁ - T'.pl.manStart (k + 1)) ≤
        T'.pl.varpiS k * (T'.pl.ofSlow k (sv + c.D) - T'.pl.manStart (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hϖ
    rw [hslow_eq]; linarith

/-- Along the stage the nodes `k` and `k + 1` stay within `N_k^(-2+3β_k)` of the centre. -/
theorem sfR_adapt_aux_drel {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    {t₁ : ℝ} (hk : 1 ≤ k)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn) (hPk : T'.pl.P k = T.pl.P k)
    (htInk : T'.pl.tIn k ≤ T.pl.t k) (htIn1 : T'.pl.tIn (k + 1) = T.pl.t k)
    (hNk1 : 1 < T.pl.N k) (hlam2 : 2 * Real.log (T.pl.N k) ≤ Real.log pn.N) (hβ : pn.β ≤ 1 / 80)
    (habsk : T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.pl.gaugeJ Cn k ≤
      T.pl.N k ^ (-2 + 9 * (T.pl.P k).β / 4))
    (habsn : pn.N ^ (-2 + 2 * pn.β) * pn.gauge (Cn pn.β) ≤ pn.N ^ (-2 + 9 * pn.β / 4)) :
    ∀ u ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel k u‖ ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ∧
    ‖T'.nodeRel (k + 1) u‖ ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) := by
  intro u hu
  have hk0 : k ≠ 0 := by omega
  have hNk : T'.pl.N k = T.pl.N k := by
    unfold Tower.TowerData.N; rw [ite_eq_right hk0, ite_eq_right hk0, hPk]
  have hNn : T'.pl.N (k + 1) = pn.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]
  have hNk0 : 0 < T.pl.N k := by linarith
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  obtain ⟨-, hL, hrel, -⟩ := hcar u hu
  have h1 := (hL k hk le_rfl).dist u ⟨htInk.trans hu.1, le_rfl⟩
  have e1 : T'.pl.N k ^ (-2 + 2 * T'.betaL k) * T'.gaugeL Cn k =
      T.pl.N k ^ (-2 + 2 * (T.pl.P k).β) * T.pl.gaugeJ Cn k := by
    unfold TowerData.betaL TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge
    rw [hNk, hPk]; congr 2; unfold Tower.TowerData.N; rw [ite_eq_right hk0]
  rw [e1] at h1
  have hmono : T.pl.N k ^ (-2 + 9 * (T.pl.P k).β / 4) ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) :=
    Real.rpow_le_rpow_of_exponent_le hNk1.le (by linarith)
  refine ⟨h1.trans (habsk.trans hmono), ?_⟩
  have h2 := hrel u ⟨by rw [htIn1]; exact hu.1, le_rfl⟩
  have e2 : T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) =
      pn.N ^ (-2 + 2 * pn.β) * pn.gauge (Cn pn.β) := by
    unfold TowerData.betaL TowerData.gaugeL; rw [hNn, hP]
  rw [e2] at h2
  have hsq : T.pl.N k ^ 2 ≤ pn.N := sfR_adapt_aux_N_sq pn hlam2
  have hpn1 : 1 ≤ pn.N := le_trans (by nlinarith) hsq
  have h3 : pn.N ^ (-2 + 9 * pn.β / 4) ≤ pn.N ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hpn1 (by linarith)
  have h4 : pn.N ^ (-(1 : ℝ)) ≤ (T.pl.N k ^ 2) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
  have h5 : (T.pl.N k ^ 2) ^ (-(1 : ℝ)) = T.pl.N k ^ (-(2 : ℝ)) := by cas
  have h6 : T.pl.N k ^ (-(2 : ℝ)) ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) :=
    Real.rpow_le_rpow_of_exponent_le hNk1.le (by linarith)
  exact h2.trans (habsn.trans (h3.trans (h4.trans (h5 ▸ h6))))

/-- From `32 log(1/β) + 80 ≤ β log N` with `β ≤ 1/80`: `log N / (2β) ≤ N^(β/12)/6`. -/
private theorem sfR_adapt_aux_polylog_of_abs14 {N β : ℝ} (hN : 1 < N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (h14 : 32 * Real.log (1 / β) + 80 ≤ β * Real.log N) :
    Real.log N / (2 * β) ≤ N ^ (β / 12) / 6 := by
  have hN0 : 0 < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos hN
  set u : ℝ := β * Real.log N / 12 with hu
  have hLβ : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hu0 : 0 < u := by linarith
  have hexp9 : Real.exp 6 * (1 / β) ^ (2 : ℝ) ≤ Real.exp (9 * u / 10) := by
    have h1 : 6 + 2 * Real.log (1 / β) ≤ 9 * u / 10 := by nlinarith
    calc Real.exp 6 * (1 / β) ^ (2 : ℝ) = Real.exp (6 + 2 * Real.log (1 / β)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos (by positivity)]; ring_nf
      _ ≤ Real.exp (9 * u / 10) := Real.exp_le_exp.2 h1
  have hexp1 : u / 10 ≤ Real.exp (u / 10) := by linarith [Real.add_one_le_exp (u / 10)]
  have hprod : (u / 10) * (Real.exp 6 * (1 / β) ^ (2 : ℝ)) ≤ Real.exp u := by
    have e : Real.exp u = Real.exp (u / 10) * Real.exp (9 * u / 10) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; exact mul_le_mul hexp1 hexp9 (by positivity) (Real.exp_pos _).le
  have he6 : (403 : ℝ) ≤ Real.exp 6 := by cega
  have hβ2 : (1 / β) ^ (2 : ℝ) = 1 / β ^ 2 := by rw [Real.rpow_two, one_div, inv_pow, one_div]
  have hmain : 40 * u / β ^ 2 ≤ Real.exp u := by
    have : 40 * u / β ^ 2 ≤ (u / 10) * (Real.exp 6 * (1 / β) ^ (2 : ℝ)) := by
      rw [hβ2]; rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [he6, hu0]
    exact this.trans hprod
  have heu : Real.exp u = N ^ (β / 12) := by
    rw [hu, Real.rpow_def_of_pos hN0]; congr 1; ring
  have hfin : Real.log N / (2 * β) = 6 * u / β ^ 2 := by rw [hu]; field_simp; ring
  rw [hfin, ← heu]
  have hstep : 36 * u / β ^ 2 ≤ 40 * u / β ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have := hstep.trans hmain
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
  have e : 6 * u / β ^ 2 * 6 = 36 * u / β ^ 2 := by ring
  linarith [e]

/-- Angle threshold from the largeness condition: `N_m^(-β_m/2) ≤ ψ` for the angle produced from
layer `m`. -/
private theorem sfR_adapt_aux_psi0thr_raw {Nm Np βm βp ψ : ℝ} (hNm : 1 < Nm)
    (hNp : 1 < Np) (hβm : 0 < βm)
    (hβm' : βm ≤ 1 / 80) (hβp : 0 < βp)
    (hψfl : 1e6 * Np ^ (-(3 * βp / 2)) ≤ ψ) (hgauge : Np ≤ (Real.log Nm / (2 * βm)) ^ (4 / βp))
    (h14 : 32 * Real.log (1 / βm) + 80 ≤ βm * Real.log Nm) :
    Nm ^ (-(βm / 2)) ≤ ψ := by
  have hNm0 : 0 < Nm := by linarith
  have hNp0 : 0 < Np := by linarith
  have hx0 : 0 ≤ Real.log Nm / (2 * βm) := by have := Real.log_pos hNm; positivity
  have hpl := sfR_adapt_aux_polylog_of_abs14 hNm hβm hβm' h14
  have h1 : Np ^ (3 * βp / 2) ≤ (Real.log Nm / (2 * βm)) ^ (6 : ℝ) := by
    calc Np ^ (3 * βp / 2) ≤ ((Real.log Nm / (2 * βm)) ^ (4 / βp)) ^ (3 * βp / 2) :=
          Real.rpow_le_rpow hNp0.le hgauge (by positivity)
      _ = (Real.log Nm / (2 * βm)) ^ (6 : ℝ) := by
        rw [← Real.rpow_mul hx0]; congr 1; field_simp; ring
  have hNb : 0 < Nm ^ (βm / 12) := Real.rpow_pos_of_pos hNm0 _
  have h2 : (Real.log Nm / (2 * βm)) ^ (6 : ℝ) ≤ (Nm ^ (βm / 12) / 6) ^ (6 : ℝ) :=
    Real.rpow_le_rpow hx0 hpl (by norm_num)
  have h3 : (Nm ^ (βm / 12) / 6) ^ (6 : ℝ) = Nm ^ (βm / 2) / 46656 := by
    rw [Real.div_rpow hNb.le (by norm_num), ← Real.rpow_mul hNm0.le]
    rw [show βm / 12 * 6 = βm / 2 by ring]; norm_num
  have hNp32 : Np ^ (3 * βp / 2) ≤ Nm ^ (βm / 2) / 46656 := h1.trans (h3 ▸ h2)
  have hNp32pos : 0 < Np ^ (3 * βp / 2) := Real.rpow_pos_of_pos hNp0 _
  have hNmb : 0 < Nm ^ (βm / 2) := Real.rpow_pos_of_pos hNm0 _
  have e1 : Np ^ (-(3 * βp / 2)) = (Np ^ (3 * βp / 2))⁻¹ := Real.rpow_neg hNp0.le _
  have e2 : Nm ^ (-(βm / 2)) = (Nm ^ (βm / 2))⁻¹ := Real.rpow_neg hNm0.le _
  rw [e1] at hψfl; rw [e2]
  have h4 : (Nm ^ (βm / 2))⁻¹ ≤ 1e6 * (Np ^ (3 * βp / 2))⁻¹ := by
    rw [inv_le_comm₀ hNmb (by positivity), mul_inv, inv_inv]
    have : (1e6 : ℝ)⁻¹ * Np ^ (3 * βp / 2) ≤ 1e-6 * (Nm ^ (βm / 2) / 46656) := by nlinarith
    nlinarith
  exact h4.trans hψfl

/-- Every landed layer satisfies `N_m^(-β_m/2) ≤ ψ₀(m)`. -/
theorem sfR_adapt_aux_psi0thr_prefix (pde : PDEIface g κc Pr) (K : KOp)
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (habs14 : ∀ m, 1 ≤ m → m ≤ k → 32 * Real.log (1 / (T.pl.P m).β) + 80 ≤
      (T.pl.P m).β * Real.log (T.pl.N m)) :
    ∀ m, 1 ≤ m → m ≤ k → T.pl.N m ^ (-((T.pl.P m).β / 2)) ≤ T.pl.psi0 m := by
  intro m hm1 hmk
  have hSR := hD.state.1
  have hN1 : ∀ j, 1 ≤ j → j ≤ k → 1 < T.pl.N j := fun j hj1 hjk ↦ by
    have h4 := hlogN4 j hj1 hjk
    by_contra h; push Not at h
    have : Real.log (T.pl.N j) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le h
    linarith
  have hβm : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβm' : (T.pl.P m).β ≤ 1 / 80 := (hSR.beta_dyadic m m hm1 le_rfl hmk).2.1
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm : m = 1 := by omega
    subst hm
    have hψ1 := sfR_adapt_aux_psi01 hD.base
    have hP1 : 1 ≤ T.pl.gaugeJ Cr 1 := by
      unfold Tower.TowerData.gaugeJ; refine Real.one_le_rpow (by linarith [hlogN4 1 le_rfl hmk]) ?_
      have := hD.cg _ hβm hβm'; have : (0 : ℝ) < 8 / (T.pl.P 1).β := by positivity
      linarith
    have habs : T.pl.N 1 ^ (-(T.pl.P 1).β) * T.pl.gaugeJ Cr 1 ≤ 1e-6 :=
      ((hD.absRing 1 le_rfl hmk).1).abs5R_drift.2.2.2
    obtain ⟨hNβ, -⟩ := chainR_pde_layer_aux_aflat_beta_of_abs (hN1 1 le_rfl hmk) hP1 habs
    have hN0 : 0 < T.pl.N 1 := by linarith [hN1 1 le_rfl hmk]
    have hhalf : (1e3 : ℝ) ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 2) := by
      have e : T.pl.N 1 ^ (T.pl.P 1).β = (T.pl.N 1 ^ ((T.pl.P 1).β / 2)) ^ (2 : ℕ) := by cas
      rw [e] at hNβ
      nlinarith [Real.rpow_nonneg hN0.le ((T.pl.P 1).β / 2)]
    rw [Real.rpow_neg hN0.le]
    calc (T.pl.N 1 ^ ((T.pl.P 1).β / 2))⁻¹ ≤ (1e3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ ≤ T.pl.psi0 1 := by norm_num; linarith
  · have hp1 : 1 ≤ m - 1 := by omega
    have hpk : m - 1 ≤ k := by omega
    have hβp : 0 < (T.pl.P (m - 1)).β := (T.pl.P (m - 1)).β_pos
    have hfloor := hD.psi0Floor (m - 1) hp1 (by omega)
    rw [show m - 1 + 1 = m by omega] at hfloor
    have habsp : T.pl.N (m - 1) ^ (-(T.pl.P (m - 1)).β) * T.pl.gaugeJ Cn (m - 1) ≤ 1e-6 :=
      ((hD.absRing (m - 1) hp1 hpk).2.1).abs5R_drift.2.2.2
    have hψ := sfR_adapt_aux_psi0k_floor (Cn := Cn)
        (k := m) hm2 (fun j hj1 hjm ↦ hlogN4 j hj1 (hjm.trans hmk)) hfloor habsp
    have hgauge := (hSR.S7_gauge (m - 1) hp1 (by omega)).2.1
    rw [show m - 1 + 1 = m by omega] at hgauge
    exact sfR_adapt_aux_psi0thr_raw (hN1 m hm1 hmk) (hN1 (m - 1) hp1 hpk) hβm hβm' hβp hψ hgauge
        (habs14 m hm1 hmk)

/-- In a reduced ring state with the base conditions, every amplitude `𝔄_i` with `i ≤ k` is at least
`10⁵`. -/
theorem sfR_adapt_aux_frakA_ge {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} {b : RingBaseParams g}
    (hSR : T.StateRed Cn k)
    (hB : T.BaseOKRing Cn b) (hκ : 0 < κc) : ∀ i, i ≤ k → (1e5 : ℝ) ≤ T.pl.frakA i := by
  intro i hi
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have hmono : T.pl.Aflat 0 ≤ T.pl.Aflat i := by
    have hApos : ∀ i, i ≤ k → 0 < T.pl.Aflat i := hSR.Aflat_pos
    have hstep : ∀ n, n + 1 ≤ k → T.pl.Aflat n ≤ T.pl.Aflat (n + 1) := by
      intro n hn
      have hρ := hSR.S7_rho (n + 1) (by omega) hn
      unfold Tower.TowerData.rho at hρ
      rw [Nat.add_sub_cancel, le_div_iff₀ (hApos n (by omega))] at hρ
      nlinarith [hApos n (by omega)]
    induction i with
    | zero => exact le_rfl
    | succ n ih => exact (ih (by omega)).trans (hstep n hi)
  unfold Tower.TowerData.frakA
  rw [← hB.normalisation, ← hA0]
  exact mul_le_mul_of_nonneg_left hmono hκ.le

/-- Under the stage records, the node background of the child has `|μ| ≤ P`,
`|∫μ| ≤ min(1, P (s - t_in))` and `‖G‖ ≤ 2P²`, with `μ` continuous. -/
theorem sfR_adapt_aux_childRows (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cε En : ℝ → ℝ) (T T' : TowerData g κc Pr)
    (k : ℕ) (s₀ : ℝ)
    (hrecs : StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s₀)
    (htk : T.pl.t k < s₀) :
    (∀ s ∈ Icc (T'.pl.tIn (k + 1)) s₀,
      |(T'.nbg (k + 1) s₀).mu s| ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ∧
          |(T'.nbg (k + 1) s₀).imu s| ≤ 1 ∧
      |(T'.nbg (k + 1) s₀).imu s| ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) *
          (s - T'.pl.tIn (k + 1)) ∧
      ‖(T'.nbg (k + 1) s₀).G s‖ ≤ 2 * (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ^ 2) ∧
    ContinuousOn (T'.nbg (k + 1) s₀).mu (Icc (T'.pl.tIn (k + 1)) s₀) := by
  have h7 : (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s₀ :=
    hrecs.2.2.2.2.2.2.1 htk
  have hat : T'.StagePDEAtRing Cr (k + 1) s₀ := h7.1
  obtain ⟨R, _, -, Kc, hH, -, -⟩ := hat
  set B := T'.nbg (k + 1) s₀
  have hP1 : 1 ≤ Kc.P := Kc.P_one
  have hPg : Kc.P ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := hH.gauge.P
  have hcont : ContinuousOn B.mu (Icc B.tIn B.τ) := hH.coefSmooth.2.2.continuousOn
  refine ⟨fun s hs ↦ ⟨hH.mu_gauge s hs, hH.imu_le s hs, ?_, ?_⟩, hcont⟩
  · have hsI : s ∈ Icc B.tIn B.τ := hs
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.tIn)
        (b := s) (f := B.mu)
      (C := (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β)) (fun x hx ↦ by
        rw [Set.uIoc_of_le hsI.1] at hx
        rw [Real.norm_eq_abs]; exact hH.mu_gauge x ⟨hx.1.le, hx.2.trans hsI.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ s - B.tIn by linarith [hsI.1])] at hint
    exact hint
  have hTh := hH.taylorTh s hs 1 (by omega)
  have h0 : (0 : R2) ∈ ball (0 : R2) 2 := mem_ball_self (by norm_num)
  have hb : 0 ≤ Kc.P ^ (1 + 1) := by positivity
  have hpd : ∀ i : Fin 2, |pd i (B.Th s) 0| ≤ Kc.P ^ 2 := fun i ↦ by
    have := Evolution.abs_iterPartial_le_of_cnormOn hb hTh [i] (by simp) 0 h0
    exact this
  have hG : ‖B.G s‖ ≤ 2 * Kc.P ^ 2 := by
    calc ‖B.G s‖ ≤ |B.G s 0| + |B.G s 1| := BoussinesqBlowup.norm_le_abs_add_abs (B.G s)
      _ = |pd 0 (B.Th s) 0| + |pd 1 (B.Th s) 0| := by simp [Layer.Background.G, e]
      _ ≤ Kc.P ^ 2 + Kc.P ^ 2 := add_le_add (hpd 0) (hpd 1)
      _ = 2 * Kc.P ^ 2 := by ring
  exact hG.trans (by nlinarith [mul_le_mul hPg hPg (by linarith) (by linarith [hP1])])

/-- If all inserted nodes stay within `1/8` of the centre on the stage, node 0 and the inserted
nodes stay within `R₀/4` of the middle of the core. -/
theorem sfR_adapt_aux_nodes_core {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ} {t₁ : ℝ}
    (hreg : T'.RunRegular k t₁) (hx0 : T'.xc 0 = 0)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s)
    (hN1 : T'.pl.N 1 = T.pl.N 1) (hβ1 : T'.betaL 1 = (T.pl.P 1).β)
    (hP1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1)
    (hlog : 4 ≤ Real.log (T.pl.N 1)) (hβ' : (T.pl.P 1).β ≤ 1 / 80)
    (habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
      T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4))
    (hrelk : ∀ s ∈ Icc (T.pl.t k) t₁, ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.tIn j ≤ s →
      ‖T'.nodeRel j s‖ ≤ 1 / 8) :
    ∀ s ∈ Icc (T.pl.t k) t₁, 0 ≤ s →
      ‖T'.node 0 s‖ ≤ g.R₀ / 4 ∧ ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.tIn j ≤ s →
      ‖T'.node j s‖ ≤ g.R₀ / 4 := by
  intro s hs hs0
  have hR : 1 ≤ g.R₀ := g.one_le_R₀
  have hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 s) :=
    (hreg.site.of_le (by norm_cast)).mono (Icc_subset_Icc_right hs.2)
  have hxc := (site_within_dTot T' s hs0 hx0 hsm).1
  obtain ⟨-, -, -, -, hL0, -, hdtot, -⟩ := hcar s hs
  rw [hN1, hβ1, hP1] at hdtot
  have hNpos := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
  have hNe : Real.exp 4 ≤ T.pl.N 1 := by
    calc Real.exp 4 ≤ Real.exp (Real.log (T.pl.N 1)) := Real.exp_le_exp.2 hlog
      _ = T.pl.N 1 := Real.exp_log hNpos
  have hN1' : 1 < T.pl.N 1 := lt_of_lt_of_le (by have := Real.add_one_le_exp (4 : ℝ); linarith) hNe
  have hsmall : T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) ≤ 1 / 50 := by
    have h3 : T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) ≤ T.pl.N 1 ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1'.le (by linarith)
    have h4 : T.pl.N 1 ^ (-(1 : ℝ)) ≤ 1 / 50 := by
      rw [Real.rpow_neg_one, inv_le_comm₀ (by linarith) (by norm_num)]
      have h50 : (50 : ℝ) ≤ Real.exp 4 := by cega
      have : ((1 : ℝ) / 50)⁻¹ = 50 := by norm_num
      rw [this]; linarith
    exact h3.trans h4
  have hxc' : ‖T'.xc s‖ ≤ 1 / 50 := hxc.trans (hdtot.trans (habs1.trans hsmall))
  have h0 := hL0.dist s ⟨hs0, le_rfl⟩
  rw [hN1, hβ1, hP1] at h0
  have hnode : ∀ j, T'.node j s = T'.xc s + T'.nodeRel j s := fun j ↦ by
    unfold TowerData.nodeRel; abel
  refine ⟨?_, fun j hj1 hjk htin ↦ ?_⟩
  · rw [hnode 0]
    calc ‖T'.xc s + T'.nodeRel 0 s‖ ≤ ‖T'.xc s‖ + ‖T'.nodeRel 0 s‖ := norm_add_le _ _
      _ ≤ 1 / 50 + 2 * (1 / 50) := by linarith [habs1.trans hsmall]
      _ ≤ g.R₀ / 4 := by linarith
  · rw [hnode j]
    calc ‖T'.xc s + T'.nodeRel j s‖ ≤ ‖T'.xc s‖ + ‖T'.nodeRel j s‖ := norm_add_le _ _
      _ ≤ 1 / 50 + 1 / 8 := add_le_add hxc' (hrelk s hs j hj1 hjk htin)
      _ ≤ g.R₀ / 4 := by linarith

/-- The child frequency above the threshold satisfies the explicit ring conditions `AbsExplicitRing`
for both gauge exponents `Cr` and `Cn`. -/
theorem sfR_adapt_aux_absChild (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ}
    {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (pn : LayerParams) (hpnβ : pn.β = βnext) (hlam1 : NStar pn.β ≤ pn.N) :
    AbsExplicitRing pn.β (Cr pn.β) pn.N Kc ∧ AbsExplicitRing pn.β (Cn pn.β) pn.N Kc := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβk' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
  have hβ0 : 0 < pn.β := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> positivity
  have hβ1 : pn.β ≤ 1 / 80 := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> linarith
  have hCr : 0 < Cr pn.β := by
    have := hD.cg _ hβ0 hβ1; have : (0 : ℝ) < 8 / pn.β := by positivity
    linarith
  have hCn : 0 < Cn pn.β := lt_of_lt_of_le hCr (hD.cn _)
  obtain ⟨hdr, hdn⟩ := hD.ndom pn.β hβ0 hβ1
  exact ⟨(nstarRing_spec thr4 Cr Kc pn.β pn.N hβ0 hβ1 hCr (hdr.trans hlam1)).2,
    (nstarRing_spec thr4 Cn Kc pn.β pn.N hβ0 hβ1 hCn (hdn.trans hlam1)).2⟩

/-- Under the carried bounds every inserted node stays within `1/8` of the centre on the stage. -/
theorem sfR_adapt_aux_relSmall (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ}
    {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁) (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N)
    (hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s) :
    ∀ s ∈ Icc (T.pl.t k) t₁, ∀ j, 1 ≤ j → j ≤ k + 1 → T'.pl.tIn j ≤ s →
    ‖T'.nodeRel j s‖ ≤ 1 / 8 := by
  intro s hs j hj1 hjk htin
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨-, hL, hrel, -⟩ := hcar s hs
  have hfin : ∀ (N β : ℝ), Real.exp 4 ≤ N → β ≤ 1 / 80 → N ^ (-2 + 9 * β / 4) ≤ 1 / 8 := by
    intro N β hN hβ
    have he : (8 : ℝ) < Real.exp 4 := by cega
    have hN1 : 1 ≤ N := by linarith
    calc N ^ (-2 + 9 * β / 4) ≤ N ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N⁻¹ := Real.rpow_neg_one N
      _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  rcases Nat.lt_or_ge k j with hlt | hle
  · have hj : j = k + 1 := by omega
    subst hj
    have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq pde K T T' k c pn t₁ hrun hpns
    have hN : T'.pl.N (k + 1) = pn.N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]
    have h2 := hrel s ⟨htin, le_rfl⟩
    have e2 : T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) =
        pn.N ^ (-2 + 2 * pn.β) * pn.gauge (Cn pn.β) := by
      unfold TowerData.betaL TowerData.gaugeL; rw [hN, hP]
    rw [e2] at h2
    have habs := (sfR_adapt_aux_absChild K hD pn hpnβ hlam.1).2.abs5R_drift.1
    have hgauge : pn.gauge (Cn pn.β) = Tower.gaugeP (Cn pn.β) pn.N := rfl
    rw [hgauge] at h2
    have hβ1 : pn.β ≤ 1 / 80 := by
      rcases hD.beta with h | h <;> rw [hpnβ, h] <;>
          linarith [(hSR.beta_dyadic k k hk le_rfl le_rfl).2.1]
    have hNk := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k
    have hsq : T.pl.N k ^ 2 ≤ pn.N := sfR_adapt_aux_N_sq pn hlam.2.1
    have hNke : Real.exp 4 ≤ T.pl.N k := by
      calc Real.exp 4 ≤ Real.exp (Real.log (T.pl.N k)) := Real.exp_le_exp.2 (hlogN4 k hk le_rfl)
        _ = T.pl.N k := Real.exp_log hNk
    have hpe : Real.exp 4 ≤ pn.N := by
      have h1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      nlinarith
    exact h2.trans (habs.trans (hfin _ _ hpe hβ1))
  · have hPj : T'.pl.P j = T.pl.P j := (hA.pl.params j hle).1.symm ▸ rfl
    have h1 := (hL j hj1 hle).dist s ⟨htin, le_rfl⟩
    have hNj : T'.pl.N j = T.pl.N j := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega), ite_eq_right (by omega), hPj]
    have e1 : T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j =
        T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.pl.gaugeJ Cn j := by
      unfold TowerData.betaL TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge
      rw [hNj, hPj]; congr 2; unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [e1] at h1
    have habs := ((hD.absRing j hj1 hle).2.1).abs5R_drift.1
    have hgauge : T.pl.gaugeJ Cn j = Tower.gaugeP (Cn (T.pl.P j).β) (T.pl.N j) := rfl
    rw [hgauge] at h1
    have hNj0 := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j
    have hNje : Real.exp 4 ≤ T.pl.N j := by
      calc Real.exp 4 ≤ Real.exp (Real.log (T.pl.N j)) := Real.exp_le_exp.2 (hlogN4 j hj1 hle)
        _ = T.pl.N j := Real.exp_log hNj0
    exact h1.trans (habs.trans (hfin _ _ hNje (hSR.beta_dyadic j j hj1 le_rfl hle).2.1))

/-- Under the stage records `sfRVarpiLo > 0`, and after the manoeuvre start the slow rate lies
between `sfRVarpiLo` and `sfRVarpiHi`. -/
theorem stepFactsR_suppliers_aux_varpi (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (η : ℝ → ℝ) (b : RingBaseParams g) (Cr Cn Cε En : ℝ → ℝ) {T : TowerData g κc Pr} {k : ℕ}
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) :
    0 < sfRVarpiLo T k pn ∧
    (T'.pl.manStart (k + 1) ≤ t₁ → sfRVarpiLo T k pn ≤ T'.pl.varpiS k ∧
      T'.pl.varpiS k ≤ sfRVarpiHi T k pn) := by
  have hk : 1 ≤ k := hSR.hk
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  refine ⟨by unfold sfRVarpiLo; rw [hpns]; positivity, fun hms ↦ ?_⟩
  obtain ⟨-, hψlo, hψhi⟩ := sfR_book_aux_psi_box hSR hκ _ K pn hrun hpns hpa (psiLo := 0)
      (psiHi := 1) (by positivity)
    ((sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num))
  have htkm : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have hAflat' : T'.pl.Aflat k = T.pl.Aflat k :=
    ((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono).1 k
      le_rfl).2.2.2.2.1
  have hAw := sfR_rec_aux_Awindow (hrec _ ⟨htkm.le, hms⟩) (T'.pl.manStart (k + 1)) ⟨htkm.le, le_rfl⟩
  obtain ⟨h1, h2, -⟩ := sfR_book_aux_varpi hSR hκ hψlo hψhi hAflat' hAw
      (varpiLo := sfRVarpiLo T k pn) (varpiHi := sfRVarpiHi T k pn)
    (by unfold sfRVarpiLo; rw [hpns]) (by unfold sfRVarpiHi; rw [hpns])
  exact ⟨h1, h2⟩

/-- In a reduced ring state `t_k ≥ 0`, the insertion times up to `k + 1` are at most `t_k`, and the
manoeuvres of the landed stages start before `t_k`. -/
theorem stepFactsR_suppliers_aux_pins {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k) :
    0 ≤ T.pl.t k ∧ (∀ m, m ≤ k + 1 → T.pl.tIn (min m k) ≤ T.pl.t k) ∧
    (∀ m, 1 ≤ m → m ≤ k → T.pl.manStart m ≤ T.pl.t k) := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j :=
    fun i j hij hjk ↦ sfR_book_aux_t_mono hSR i j hij hjk
  have h0 : 0 ≤ T.pl.t k := by have := hmono 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at this
  refine ⟨h0, fun m hm ↦ ?_, fun m hm1 hmk ↦ ?_⟩
  · unfold Tower.TowerData.tIn
    rcases Nat.eq_zero_or_pos (min m k) with h | h
    · rw [h]; simp [hSR.t_zero, h0]
    · exact hmono _ _ (by omega) le_rfl
  · exact ((hSR.man_mem m hm1 hmk).2).le.trans (hmono m k hmk le_rfl)

/-- From the stage PDE at the child, the node background velocity vanishes at the node and its mixed
partials up to order `M` are at most `P^(M+1)` there. -/
theorem stepFactsR_suppliers_aux_KJrows (T' : TowerData g κc Pr) (Cr : ℝ → ℝ)
    (k : ℕ) (s₀ : ℝ)
    (hat : T'.StagePDEAtRing Cr (k + 1) s₀) :
    ∀ t ∈ Icc (T'.pl.tIn (k + 1)) s₀, (T'.nbg (k + 1) s₀).U t 0 = 0 ∧ ∀ (q : Fin 2) (a b' : ℕ),
      a + b' ≤ (T'.pl.P (k + 1)).M →
      ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) s₀).U t x q) (Metric.ball 0 2) ∧
      |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) s₀).U t x q) 0| ≤
        (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) ^ ((T'.pl.P (k + 1)).M + 1) := by
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hat
  set B := T'.nbg (k + 1) s₀
  set p := T'.pl.P (k + 1)
  have hP1 : 1 ≤ Kc.P := Kc.P_one
  have hPg : Kc.P ≤ p.gauge (Cr p.β) := hH.gauge.P
  have hwf := hH.wf
  intro t ht
  have htB : t ∈ Icc B.tIn B.τ := ht
  refine ⟨hwf.restU t htB, fun q a b' hab ↦ ⟨?_, ?_⟩⟩
  · have hslab := hwf.smoothU_slab
    have hr₀ : 4 ≤ g.r₀ := by have := g.R₀_le; have := g.one_le_R₀; linarith
    have hsub : ∀ x ∈ Metric.ball (0 : R2) 2, (t, x) ∈
        Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) := by
      intro x hx
      refine ⟨htB, ?_⟩
      change -(3 * g.r₀ / 4) < x 1
      have h1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
      have h2 : ‖x‖ < 2 := by simpa using hx
      have := neg_abs_le (x 1)
      linarith
    have hcomp : ContDiffOn ℝ ∞ (fun x : R2 ↦ B.U t x) (Metric.ball 0 2) :=
      hslab.comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx ↦ hsub x hx)
    have : (fun x ↦ B.U t x q) = fun x ↦ (EuclideanSpace.proj q : R2 →L[ℝ] ℝ) (B.U t x) := by
      ext x; simp
    rw [this]; exact (EuclideanSpace.proj q : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hcomp
  · have hk : a + b' ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith [hab]
    have hT := hH.taylorU t htB q (a + b') hk
    have hb : 0 ≤ Kc.P ^ (a + b' + 1) := by positivity
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
    have hw : (List.replicate a (0 : Fin 2) ++ List.replicate b' (1 : Fin 2)).length ≤
        a + b' := by simp
    have h1 := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hb hT _ hw 0 h0
    have h2 : Analysis.mixedPartial a b' (fun x ↦ B.U t x q) 0 =
        iteratedPartialDeriv (List.replicate a (0 : Fin 2) ++ List.replicate b' (1 : Fin 2))
          (fun x ↦ B.U t x q) 0 := rfl
    rw [h2]
    refine h1.trans ?_
    have hg1 : 1 ≤ p.gauge (Cr p.β) := hP1.trans hPg
    calc Kc.P ^ (a + b' + 1) ≤
          p.gauge (Cr p.β) ^ (a + b' + 1) := pow_le_pow_left₀ (by linarith) hPg _
      _ ≤ p.gauge (Cr p.β) ^ (p.M + 1) := pow_le_pow_right₀ hg1 (by omega)

/-- The phase offset of the base layer is at most the distance travelled by the centre. -/
theorem stepFactsR_suppliers_aux_basePhaseOff (T' : TowerData g κc Pr) (s : ℝ) (hs : 0 ≤ s)
    (hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 s)) :
    |T'.basePhaseOff s| ≤ T'.dTot 0 s := by
  rcases eq_or_lt_of_le hs with h0 | hspos
  · subst h0; simp [TowerData.basePhaseOff, TowerData.dTot]
  have hg'c : ContinuousOn (derivWithin T'.xc (Icc 0 s)) (Icc 0 s) :=
    hsm.continuousOn_derivWithin (uniqueDiffOn_Icc hspos) le_rfl
  have heq : ∀ x ∈ Ioo 0 s, T'.xcDot x = derivWithin T'.xc (Icc 0 s) x := by
    intro x hx
    change derivWithin T'.xc (Ici 0) x = derivWithin T'.xc (Icc 0 s) x
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1),
        derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hint : IntervalIntegrable (fun u ↦ ‖derivWithin T'.xc (Icc 0 s) u‖) volume 0 s :=
    (hg'c.intervalIntegrable_of_Icc hspos.le).norm
  have hn : ∀ u, ‖T'.pl.xiN 0 u‖ = 1 := fun u ↦ by
    have : T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := by unfold Tower.TowerData.xiN; simp
    rw [this]; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0 : ℝ) s → ‖inner ℝ (T'.pl.xiN 0 x) (T'.xcDot x)‖ ≤
      ‖derivWithin T'.xc (Icc 0 s) x‖ := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume s] with x hxs hx
    rw [← heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxs⟩, Real.norm_eq_abs]
    calc |inner ℝ (T'.pl.xiN 0 x) (T'.xcDot x)| ≤
          ‖T'.pl.xiN 0 x‖ * ‖T'.xcDot x‖ := abs_real_inner_le_norm _ _
      _ = ‖T'.xcDot x‖ := by rw [hn, one_mul]
  have hae2 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) s → ‖derivWithin T'.xc (Icc 0 s) x‖ =
      ‖T'.xcDot x‖ := by
    filter_upwards [MeasureTheory.Measure.ae_ne volume s] with x hxs hx
    rw [Set.uIoc_of_le hspos.le] at hx
    rw [heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxs⟩]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hspos.le hae hint
  rw [Real.norm_eq_abs] at h1
  unfold TowerData.basePhaseOff TowerData.dTot
  refine h1.trans (le_of_eq ?_)
  exact intervalIntegral.integral_congr_ae hae2

/-- For `0 < ψ₀ ≤ 1` the level floor satisfies `ψ₀/32 ≤ sfRLev ≤ 1/4`. -/
private theorem stepFactsR_suppliers_aux_lev (pn : LayerParams) (h0 : 0 < pn.psi0)
    (h1 : pn.psi0 ≤ 1) :
    pn.psi0 / 32 ≤ sfRLev pn ∧ sfRLev pn ≤ 1 / 4 := by
  unfold sfRLev
  have hhalf : (2 : ℝ) ^ (-(1/2 : ℝ)) * (2 : ℝ) ^ (-(1/2 : ℝ)) = 1 / 2 := by cas
  rw [hhalf]
  set x := pn.psi0
  have hs1 : 1 ≤ Real.sqrt (1 + (7 / x) ^ 2) := by cas
  have hs8 : Real.sqrt (1 + (7 / x) ^ 2) ≤ 8 / x := by
    rw [Real.sqrt_le_left] <;> [skip; positivity]
    have hx2 : 0 < x ^ 2 := by positivity
    rw [div_pow, div_pow, show (1 : ℝ) + 7 ^ 2 / x ^ 2 = (x ^ 2 + 49) / x ^ 2 by field_simp; ring]
    rw [div_le_div_iff_of_pos_right hx2]
    nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc x / 32 * (2 * Real.sqrt (1 + (7 / x) ^ 2)) ≤ x / 32 * (2 * (8 / x)) := by gcongr
      _ = 1 / 2 := by field_simp; ring
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- With units in the amplitude window, `4 σ_k / sfRVarpiLo ≤ 4.3/ψ₀`. -/
private theorem stepFactsR_suppliers_aux_KD_over_varpi {T : TowerData g κc Pr} {Cn : ℝ → ℝ} {k : ℕ}
    (hSR : T.StateRed Cn k) (hκ : 0 < κc)
    (pn : LayerParams) (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)) :
    4 * T.pl.sigmaFlat k / sfRVarpiLo T k pn ≤ 4.3 / pn.psi0 := by
  have hk : 1 ≤ k := hSR.hk
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  set alo : ℝ := κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) with halo
  set ahi : ℝ := κc * (Real.exp 0.123 * T.pl.Aflat k) with hahi
  have halo0 : 0 < alo := by positivity
  have ha0 : 0 < pn.aPrev := pn.aPrev_pos
  have hψ : pn.psi0 = pn.steer * pn.aPrev ^ (-(1 / 3 : ℝ)) := rfl
  have hψpos : 0 < pn.psi0 := by rw [hψ, hpns]; positivity
  have hϖ : sfRVarpiLo T k pn = pn.steer * ahi ^ (-(1 / 3 : ℝ)) * Real.sqrt alo := rfl
  have hϖpos : 0 < sfRVarpiLo T k pn := by rw [hϖ, hpns]; positivity
  have hσ : T.pl.sigmaFlat k = Real.sqrt (κc * T.pl.Aflat k) := rfl
  have hψle : pn.psi0 ≤ pn.steer * alo ^ (-(1 / 3 : ℝ)) := by
    rw [hψ, hpns]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos halo0 hpa.1 (by norm_num)) hθ.le
  have hsq : Real.sqrt (κc * T.pl.Aflat k) = Real.exp (5e-7) * Real.sqrt alo := by
    rw [halo, show κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) =
        Real.exp (-(1e-6 : ℝ)) * (κc * T.pl.Aflat k) by ring,
      Real.sqrt_mul (Real.exp_pos _).le, ← mul_assoc]
    have : Real.exp (5e-7) * Real.sqrt (Real.exp (-(1e-6 : ℝ))) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; norm_num
    rw [this, one_mul]
  have hratio : alo ^ (-(1 / 3 : ℝ)) = Real.exp ((0.123 + 1e-6) / 3) * ahi ^ (-(1 / 3 : ℝ)) := by
    have e1 : ahi = Real.exp (0.123 + 1e-6) * alo := by
      rw [hahi, halo, Real.exp_add]
      have : Real.exp (1e-6 : ℝ) * Real.exp (-(1e-6 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
      calc κc * (Real.exp 0.123 * T.pl.Aflat k) =
            κc * (Real.exp 0.123 * T.pl.Aflat k) *
            (Real.exp (1e-6 : ℝ) * Real.exp (-(1e-6 : ℝ))) := by rw [this, mul_one]
        _ = _ := by ring
    rw [e1, Real.mul_rpow (Real.exp_pos _).le halo0.le, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    rw [show (0.123 + 1e-6) / 3 + (0.123 + 1e-6) * -(1 / 3 : ℝ) = 0 by ring, Real.exp_zero, one_mul]
  have hexp : Real.exp ((0.123 + 1e-6) / 3) * Real.exp (5e-7) ≤ 1.05 := by cega
  rw [div_le_div_iff₀ hϖpos hψpos]
  calc 4 * T.pl.sigmaFlat k * pn.psi0 ≤ 4 * (Real.exp (5e-7) * Real.sqrt alo) *
        (pn.steer * alo ^ (-(1 / 3 : ℝ))) := by
        rw [hσ, hsq]; exact mul_le_mul_of_nonneg_left hψle (by positivity)
    _ = 4 * (Real.exp ((0.123 + 1e-6) / 3) * Real.exp (5e-7)) *
        (pn.steer * ahi ^ (-(1 / 3 : ℝ)) * Real.sqrt alo) := by
        grind
    _ ≤ 4 * 1.05 * (pn.steer * ahi ^ (-(1 / 3 : ℝ)) * Real.sqrt alo) := by
        have : 0 ≤ pn.steer * ahi ^ (-(1 / 3 : ℝ)) * Real.sqrt alo := by rw [hpns]; positivity
        nlinarith [hexp]
    _ ≤ 4.3 * sfRVarpiLo T k pn := by rw [hϖ]; nlinarith [hϖpos]

/-- Lower bound `ψ₀^9 ψ₀(k)⁴ / 10¹⁶ ≤ sfRDenFloor` on the denominator floor of the stage. -/
private theorem stepFactsR_suppliers_aux_denFloor_lo (T : TowerData g κc Pr) (k : ℕ)
    (pn : LayerParams)
    (hx : 0 < pn.psi0) (hx1 : pn.psi0 ≤ 1 / 100) (hy : 0 < (T.pl.P k).psi0)
    (hy1 : (T.pl.P k).psi0 ≤ 1 / 100)
    (hσ : 0 < T.pl.sigmaFlat k) (hϖ : 0 < sfRVarpiLo T k pn)
    (hr : 4 * T.pl.sigmaFlat k / sfRVarpiLo T k pn ≤ 4.3 / pn.psi0) (hZ : 0.00702 ≤ flatZ) :
    pn.psi0 ^ 9 * (T.pl.P k).psi0 ^ 4 / 1e16 ≤ sfRDenFloor T k pn (4 * T.pl.sigmaFlat k) := by
  set x := pn.psi0
  set y := (T.pl.P k).psi0
  obtain ⟨hlevlo, hlevhi⟩ := stepFactsR_suppliers_aux_lev pn hx (by linarith)
  set lev := sfRLev pn
  have hlev0 : 0 < lev := lt_of_lt_of_le (by positivity) hlevlo
  set Xc := sfRXc pn
  set Xp := sfRXp T k
  have hXc : Xc = 65 / 10 / x := rfl
  have hXp : Xp = 65 / 10 / y := rfl
  have hXc0 : 0 < Xc := by rw [hXc]; positivity
  have hXp0 : 0 < Xp := by rw [hXp]; positivity
  set W : ℝ := Xc * Xp / lev with hW
  have hWhi : W ≤ 1352 / (x ^ 2 * y) := by
    rw [hW, hXc, hXp, div_le_div_iff₀ hlev0 (by positivity)]
    have : 65 / 10 / x * (65 / 10 / y) * (x ^ 2 * y) = 42.25 * x := by field_simp; ring
    rw [this]
    calc 42.25 * x = 1352 * (x / 32) := by ring
      _ ≤ 1352 * lev := by nlinarith
  have hWlo : 1e6 ≤ W := by
    rw [hW, hXc, hXp, le_div_iff₀ hlev0]
    have h1 : 65 / 10 / x * (65 / 10 / y) = 42.25 / (x * y) := by field_simp; ring
    rw [h1]
    have hxy : x * y ≤ 1 / 10000 := by nlinarith
    have : 42.25 / (1 / 10000) ≤ 42.25 / (x * y) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hxy
    nlinarith
  have hW0 : 0 ≤ W := by linarith
  have he4 : Real.exp (-4) ≤ 0.0186 := by cega
  have hcZ : 7 * (Real.exp (-4) / flatZ) * 2 ≤ 40 := by
    have hZ0 : 0 < flatZ := by linarith
    have : Real.exp (-4) / flatZ ≤ 2.7 := by
      rw [div_le_iff₀ hZ0]; nlinarith [Real.exp_pos (-4 : ℝ)]
    linarith
  have hA : (4 * T.pl.sigmaFlat k + 4 * T.pl.sigmaFlat k) / sfRVarpiLo T k pn *
      (4 / 3) ≤ 11.5 / x := by
    calc _ = (4 * T.pl.sigmaFlat k / sfRVarpiLo T k pn) * (8 / 3) := by ring
      _ ≤ (4.3 / x) * (8 / 3) := mul_le_mul_of_nonneg_right hr (by norm_num)
      _ = (4.3 * (8 / 3)) / x := by ring
      _ ≤ 11.5 / x := div_le_div_of_nonneg_right (by norm_num) hx.le
  have hCsig : sfRCSig T k pn (4 * T.pl.sigmaFlat k) ≤ 11.5 / x * (W * (1 + W)) + 40 := by
    change (4 * T.pl.sigmaFlat k + 4 * T.pl.sigmaFlat k) * (Xc * Xp / lev) * (1 + Xc * Xp / lev) /
        sfRVarpiLo T k pn * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2 ≤ _
    rw [← hW]
    have e1 : (4 * T.pl.sigmaFlat k + 4 * T.pl.sigmaFlat k) * W * (1 + W) /
        sfRVarpiLo T k pn * (4 / 3) =
        ((4 * T.pl.sigmaFlat k + 4 * T.pl.sigmaFlat k) / sfRVarpiLo T k pn * (4 / 3)) *
          (W * (1 + W)) := by
      ring
    rw [e1]
    have hWW : 0 ≤ W * (1 + W) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hA hWW]
  set Bd := sfRBd T k pn (4 * T.pl.sigmaFlat k)
  have hBdeq : Bd = 16 * (1 + 16 / 10 * sfRCSig T k pn (4 * T.pl.sigmaFlat k)) := rfl
  have hCsig0 : 0 ≤ sfRCSig T k pn (4 * T.pl.sigmaFlat k) := by
    change 0 ≤ (4 * T.pl.sigmaFlat k + 4 * T.pl.sigmaFlat k) * (Xc * Xp / lev) *
        (1 + Xc * Xp / lev) /
        sfRVarpiLo T k pn * (4 / 3) +
        7 * (Real.exp (-4) / flatZ) * 2
    have : 0 ≤ Real.exp (-4) / flatZ := div_nonneg (Real.exp_pos _).le (by linarith)
    positivity
  have hBd0 : 0 ≤ Bd := by rw [hBdeq]; nlinarith [hCsig0]
  have hBd : 1 + Bd ≤ 600 * W ^ 2 / x := by
    rw [hBdeq]
    have hu : 100 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    set u := 1 / x with hu'
    have e2 : 11.5 / x = 11.5 * u := by rw [hu']; ring
    have e3 : 600 * W ^ 2 / x = 600 * W ^ 2 * u := by rw [hu']; ring
    rw [e2] at hCsig
    rw [e3]
    have huW : 1e8 ≤ u * W := by nlinarith
    have hW1 : 0 ≤ W - 1 := by linarith
    have h3 : 0 ≤ u * W * (W - 1) := by positivity
    nlinarith [hCsig, huW, h3]
  have key : x ^ 9 * y ^ 4 / 1e16 ≤
      lev ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + max Bd 0)) := by
    rw [max_eq_left hBd0]
    have hden0 : 0 < (1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + Bd) := by positivity
    have h7c : 1 + Xc ≤ 7.5 / x := by
      rw [hXc, show (1 : ℝ) + 65 / 10 / x = (x + 6.5) / x by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    have h7p : 1 + Xp ≤ 7.5 / y := by
      rw [hXp, show (1 : ℝ) + 65 / 10 / y = (y + 6.5) / y by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hy.le
    have hdenhi : (1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + Bd) ≤
        (7.5 / x) ^ 2 * (7.5 / y) ^ 2 * (5 / 4) * (600 * W ^ 2 / x) := by
      have hl : 1 + lev ≤ 5 / 4 := by linarith
      gcongr
    have hnum : (x / 32) ^ 2 ≤ lev ^ 2 := pow_le_pow_left₀ (by positivity) hlevlo 2
    have hW2 : W ^ 2 ≤ (1352 / (x ^ 2 * y)) ^ 2 := pow_le_pow_left₀ hW0 hWhi 2
    calc x ^ 9 * y ^ 4 / 1e16 ≤
          (x / 32) ^ 2 / ((7.5 / x) ^ 2 * (7.5 / y) ^ 2 * (5 / 4) * (600 * W ^ 2 / x)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have e : x ^ 9 * y ^ 4 * ((7.5 / x) ^ 2 * (7.5 / y) ^ 2 * (5 / 4) * (600 * W ^ 2 / x)) =
              7.5 ^ 4 * (5 / 4) * 600 * (x ^ 6 * y ^ 2 * W ^ 2) := by field_simp
          rw [e]
          have e2 : x ^ 6 * y ^ 2 * (1352 / (x ^ 2 * y)) ^ 2 = 1352 ^ 2 * x ^ 2 := by field_simp
          have h3 : x ^ 6 * y ^ 2 * W ^ 2 ≤ 1352 ^ 2 * x ^ 2 := by
            rw [← e2]; exact mul_le_mul_of_nonneg_left hW2 (by positivity)
          have h4 : (7.5 : ℝ) ^ 4 * (5 / 4) * 600 * (x ^ 6 * y ^ 2 * W ^ 2) ≤
              7.5 ^ 4 * (5 / 4) * 600 * (1352 ^ 2 * x ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (by norm_num)
          refine h4.trans ?_
          have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
          have : (7.5 : ℝ) ^ 4 * (5 / 4) * 600 * (1352 ^ 2 * x ^ 2) =
              (7.5 ^ 4 * (5 / 4) * 600 * 1352 ^ 2) * x ^ 2 := by ring
          rw [this, show (x / 32) ^ 2 * (1e16 : ℝ) = (1e16 / 1024) * x ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hx2
      _ ≤ (x / 32) ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + Bd)) :=
        div_le_div_of_nonneg_left (by positivity) hden0 hdenhi
      _ ≤ lev ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + Bd)) :=
        div_le_div_of_nonneg_right hnum hden0.le
  change x ^ 9 * y ^ 4 / 1e16 ≤
      min lev 1 ^ 2 / ((1 + Xc) ^ 2 * (1 + Xp) ^ 2 * (1 + lev) * (1 + max Bd 0))
  rw [min_eq_left (by linarith : lev ≤ 1)]
  exact key

/-- Power comparison behind the margin check: `N^(-2+3β) ≤ c x^9 y⁴ / 10¹⁶` when
`x ≥ N^(-β/2) P^(-1/2)`, `y ≥ 1/P` and `P ≥ 10¹⁶`. -/
private theorem stepFactsR_suppliers_aux_rho_engine {N P β c x y : ℝ} (hN : 1 < N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80) (hP : 1 ≤ P) (hP16 : 1e16 ≤ P)
    (habs : N ^ (-β) * P ≤ 1e-6) (hc : 1 / P ≤ c) (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : N ^ (-(β / 2)) * P ^ (-(1 / 2 : ℝ)) ≤ x) (hy : P ^ (-(1 : ℝ)) ≤ y) :
    N ^ (-2 + 3 * β) ≤ c * (x ^ 9 * y ^ 4 / 1e16) := by
  have hN0 : 0 < N := by linarith
  have hP0 : 0 < P := by linarith
  have hbeats := sfR_adapt_aux_beats (c := c) (A := 9 / 2)
      (B := 19 / 2) hN hP habs hc (by norm_num) (by nlinarith)
  refine hbeats.trans ?_
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have hx9 : (N ^ (-(β / 2)) * P ^ (-(1 / 2 : ℝ))) ^ (9 : ℕ) ≤ x ^ 9 :=
    pow_le_pow_left₀ (by positivity) hx 9
  have hy4 : (P ^ (-(1 : ℝ))) ^ (4 : ℕ) ≤ y ^ 4 := pow_le_pow_left₀ (by positivity) hy 4
  have e9 : (N ^ (-(β / 2)) * P ^ (-(1 / 2 : ℝ))) ^ (9 : ℕ) =
      N ^ (-(9 / 2 * β)) * P ^ (-(9 / 2 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
        ← Real.rpow_mul hP0.le]
    congr 2 <;> push_cast <;> ring
  have e4 : (P ^ (-(1 : ℝ))) ^ (4 : ℕ) = P ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; norm_num
  rw [e9] at hx9; rw [e4] at hy4
  have h16 : P ^ (-(1 : ℝ)) ≤ 1 / 1e16 := by
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hP16
  have esplit : P ^ (-(19 / 2 : ℝ)) = P ^ (-(9 / 2 : ℝ)) * P ^ (-(4 : ℝ)) * P ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
  have hB0 : 0 ≤ P ^ (-(4 : ℝ)) := by positivity
  calc N ^ (-(9 / 2 * β)) * P ^ (-(19 / 2 : ℝ))
      = (N ^ (-(9 / 2 * β)) * P ^ (-(9 / 2 : ℝ))) * P ^ (-(4 : ℝ)) * P ^ (-(1 : ℝ)) := by
        rw [esplit]; ring
    _ ≤ x ^ 9 * y ^ 4 * (1 / 1e16) := by
        exact mul_le_mul (mul_le_mul hx9 hy4 hB0 (by positivity)) h16 (by positivity)
            (by positivity)
    _ = x ^ 9 * y ^ 4 / 1e16 := by ring

/-- The gauges of the landed layers are at least `10¹⁶` once `log N_j ≥ 4`. -/
private theorem stepFactsR_suppliers_aux_P_big (K : KOp)
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ}
    {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) :
    ∀ j, 1 ≤ j → j ≤ k → (1e16 : ℝ) ≤ T.pl.gaugeJ Cn j ∧ (1e16 : ℝ) ≤ T.pl.gaugeJ Cr j := by
  intro j hj1 hjk
  have hSR := hD.state.1
  have hβ : 0 < (T.pl.P j).β := (T.pl.P j).β_pos
  have hβ' : (T.pl.P j).β ≤ 1 / 80 := (hSR.beta_dyadic j j hj1 le_rfl hjk).2.1
  have hCr : (27 : ℝ) ≤ Cr (T.pl.P j).β := by
    have h := hD.cg _ hβ hβ'
    have : (640 : ℝ) ≤ 8 / (T.pl.P j).β := by rw [le_div_iff₀ hβ]; nlinarith
    linarith
  have hCn : (27 : ℝ) ≤ Cn (T.pl.P j).β := hCr.trans (hD.cn _)
  have hlog : (4 : ℝ) ≤ Real.log (T.pl.N j) := hlogN4 j hj1 hjk
  have hlog1 : (1 : ℝ) ≤ Real.log (T.pl.N j) := by linarith
  have base : (1e16 : ℝ) ≤ Real.log (T.pl.N j) ^ (27 : ℝ) := by
    rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (1e16 : ℝ) ≤ (4 : ℝ) ^ 27 := by norm_num
      _ ≤ Real.log (T.pl.N j) ^ 27 := pow_le_pow_left₀ (by norm_num) hlog 27
  unfold Tower.TowerData.gaugeJ
  exact ⟨base.trans (Real.rpow_le_rpow_of_exponent_le hlog1 hCn),
      base.trans (Real.rpow_le_rpow_of_exponent_le hlog1 hCr)⟩

/-- The angle of layer `k` is at least `1/P_k`. -/
private theorem stepFactsR_suppliers_aux_psi0k_ge (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) :
    1 / T.pl.gaugeJ Cn k ≤ T.pl.psi0 k := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  obtain ⟨hP16, -⟩ := stepFactsR_suppliers_aux_P_big K hD hlogN4 k hk le_rfl
  have hP0 : 0 < T.pl.gaugeJ Cn k := by linarith
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk' : k = 1 := by omega
    subst hk'
    have hψ1 := sfR_adapt_aux_psi01 hD.base
    calc 1 / T.pl.gaugeJ Cn 1 ≤
          1 / 1e16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hP16
      _ ≤ T.pl.psi0 1 := by linarith
  · have hp1 : 1 ≤ k - 1 := by omega
    have hpk : k - 1 ≤ k := by omega
    have hfloor := hD.psi0Floor (k - 1) hp1 (by omega)
    rw [show k - 1 + 1 = k by omega] at hfloor
    have habsp : T.pl.N (k - 1) ^ (-(T.pl.P (k - 1)).β) * T.pl.gaugeJ Cn (k - 1) ≤ 1e-6 :=
      ((hD.absRing (k - 1) hp1 hpk).2.1).abs5R_drift.2.2.2
    have hψ := sfR_adapt_aux_psi0k_floor (Cn := Cn) (k := k) hk2 hlogN4 hfloor habsp
    have hN1 : 1 < T.pl.N k := by
      by_contra h; push Not at h
      have : Real.log (T.pl.N k) ≤ 0 :=
        Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
      linarith [hlogN4 k hk le_rfl]
    have hNp1 : 1 < T.pl.N (k - 1) := by
      by_contra h; push Not at h
      have : Real.log (T.pl.N (k - 1)) ≤ 0 :=
        Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1)).le h
      linarith [hlogN4 (k - 1) hp1 hpk]
    have hNp0 : 0 < T.pl.N (k - 1) := by linarith
    have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
    have hβp : 0 < (T.pl.P (k - 1)).β := (T.pl.P (k - 1)).β_pos
    have hgauge := (hSR.S7_gauge (k - 1) hp1 (by omega)).2.1
    rw [show k - 1 + 1 = k by omega] at hgauge
    have hlogk : 0 < Real.log (T.pl.N k) := by linarith [hlogN4 k hk le_rfl]
    have hx0 : 0 ≤ Real.log (T.pl.N k) / (2 * (T.pl.P k).β) := by positivity
    have h1 : T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2) ≤
        (Real.log (T.pl.N k) / (2 * (T.pl.P k).β)) ^ (6 : ℝ) := by
      calc T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2) ≤
            ((Real.log (T.pl.N k) / (2 * (T.pl.P k).β)) ^ (4 / (T.pl.P (k - 1)).β)) ^
            (3 * (T.pl.P (k - 1)).β / 2) :=
            Real.rpow_le_rpow hNp0.le hgauge (by positivity)
        _ = _ := by rw [← Real.rpow_mul hx0]; congr 1; field_simp; ring
    have hPk1 : 1 ≤ T.pl.gaugeJ Cn k := by linarith
    have habsk : T.pl.N k ^ (-(T.pl.P k).β) * T.pl.gaugeJ Cn k ≤ 1e-6 :=
      ((hD.absRing k hk le_rfl).2.1).abs5R_drift.2.2.2
    obtain ⟨-, hβlog⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hN1 hPk1 habsk
    have hq : Real.log (T.pl.N k) / (2 * (T.pl.P k).β) ≤ Real.log (T.pl.N k) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (Real.log (T.pl.N k) / (2 * (T.pl.P k).β)) ^ (6 : ℝ) ≤
        (Real.log (T.pl.N k) ^ 2) ^ (6 : ℝ) := Real.rpow_le_rpow hx0 hq (by norm_num)
    have h3 : (Real.log (T.pl.N k) ^ 2) ^ (6 : ℝ) = Real.log (T.pl.N k) ^ (12 : ℝ) := by cas
    have hCn12 : (12 : ℝ) ≤ Cn (T.pl.P k).β := by
      have hβ' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
      have h := hD.cg _ hβk hβ'
      have : (640 : ℝ) ≤ 8 / (T.pl.P k).β := by rw [le_div_iff₀ hβk]; nlinarith
      linarith [hD.cn (T.pl.P k).β]
    have h4 : Real.log (T.pl.N k) ^ (12 : ℝ) ≤ T.pl.gaugeJ Cn k := by
      unfold Tower.TowerData.gaugeJ
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [hlogN4 k hk le_rfl]) hCn12
    have hNP : T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2) ≤ T.pl.gaugeJ Cn k :=
      h1.trans (h2.trans (h3 ▸ h4))
    have hpos : 0 < T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2) := Real.rpow_pos_of_pos hNp0 _
    have e : T.pl.N (k - 1) ^ (-(3 * (T.pl.P (k - 1)).β / 2)) =
        (T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2))⁻¹ := by
      cas
    rw [e] at hψ
    calc 1 / T.pl.gaugeJ Cn k ≤
          1 / T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2) := div_le_div_of_nonneg_left
          (by norm_num) hpos hNP
      _ ≤ 1e6 * (T.pl.N (k - 1) ^ (3 * (T.pl.P (k - 1)).β / 2))⁻¹ := by
        rw [one_div]; nlinarith [inv_pos.2 hpos]
      _ ≤ T.pl.psi0 k := hψ

/-- The child angle is at least `N_k^(-β_k/2) P_k^(-1/2)`. -/
private theorem stepFactsR_suppliers_aux_psi0next_ge (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun pde K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)) :
    T.pl.N k ^ (-((T.pl.P k).β / 2)) * T.pl.gaugeJ Cn k ^ (-(1 / 2 : ℝ)) ≤ T'.pl.psi0 (k + 1) := by
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hk : 1 ≤ k := hSR.hk
  obtain ⟨hP16, -⟩ := stepFactsR_suppliers_aux_P_big K hD hlogN4 k hk le_rfl
  have hP0 : 0 < T.pl.gaugeJ Cn k := by linarith
  have hNk1 : 1 < T.pl.N k := by
    by_contra h; push Not at h
    have : Real.log (T.pl.N k) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
    linarith [hlogN4 k hk le_rfl]
  have hNk0 : 0 < T.pl.N k := by linarith
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hNb : 0 < T.pl.N k ^ ((T.pl.P k).β / 2) := Real.rpow_pos_of_pos hNk0 _
  have hPh : 0 < T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have eL : T.pl.N k ^ (-((T.pl.P k).β / 2)) * T.pl.gaugeJ Cn k ^ (-(1 / 2 : ℝ)) =
      (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hNk0.le, Real.rpow_neg hP0.le, mul_inv]
  rw [eL]
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk' : k = 1 := by omega
    subst hk'
    have hP : T'.pl.P 2 = pn := sfR_book_aux_pn_eq pde K T T' 1 c pn t₁ hrun hpns
    have hN0 : 0 < T.pl.N 1 := by linarith
    obtain ⟨-, -, hAhi⟩ := sfR_adapt_aux_Aflat_k pde hD.state
    have hψ1 := sfR_adapt_aux_psi01 hD.base
    have hNβ : (T.pl.P 1).thetaPark * T.pl.N 1 = T.pl.N 1 ^ (T.pl.P 1).β := by
      have hN : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; simp
      have hNp : 0 < (T.pl.P 1).N := (T.pl.P 1).N_pos
      rw [hN]; unfold LayerParams.thetaPark
      rw [show (T.pl.P 1).N ^ (-1 + (T.pl.P 1).β) * (T.pl.P 1).N =
          (T.pl.P 1).N ^ (-1 + (T.pl.P 1).β) * (T.pl.P 1).N ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hNp]; congr 1; ring
    have hNβpos : 0 < T.pl.N 1 ^ (T.pl.P 1).β := Real.rpow_pos_of_pos hN0 _
    have hA : T.pl.Aflat 1 ≤ 30400 * T.pl.N 1 ^ (T.pl.P 1).β := by nlinarith
    have hκle : κc ≤ 1e5 := by
      have hn := hD.base.normalisation
      have hA0 := T.pl.base.A0_ge
      nlinarith
    have hexp : Real.exp (0.123 : ℝ) ≤ 1.14 := by cega
    have ha : pn.aPrev ≤ 3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β := by
      calc pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat 1) := hpa.2
        _ ≤ 1e5 * (1.14 * (30400 * T.pl.N 1 ^ (T.pl.P 1).β)) := by
            have := hSR.Aflat_pos 1 le_rfl
            exact mul_le_mul hκle (mul_le_mul hexp hA this.le (by norm_num))
                (by positivity) (by norm_num)
        _ ≤ 3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β := by nlinarith
    have ha0 : 0 < pn.aPrev := pn.aPrev_pos
    have hθ : T.pl.steerSched 2 = 0.45 / Real.sqrt 2 := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; simp
    have hψ : T'.pl.psi0 2 = 0.45 / Real.sqrt 2 * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hP, hpns, hθ]
    have hs : Real.sqrt 2 ≤ 1.415 := by cega
    have hθlo : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hcub : (3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β) ^ (-(1 / 3 : ℝ)) ≤ pn.aPrev ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha0 ha (by norm_num)
    have hcub2 : (1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3)) ≤
        (3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hNβpos.le, ← Real.rpow_mul hN0.le]
      have e : (T.pl.P 1).β * -(1 / 3 : ℝ) = -((T.pl.P 1).β / 3) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN0.le _)
      rw [Real.rpow_neg (by norm_num), one_div]
      have hp : 0 < (3.5e9 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      have hle : (3.5e9 : ℝ) ^ (1 / 3 : ℝ) ≤ 1520 := by cega
      exact inv_anti₀ hp hle
    have hψlo : 0.318 * ((1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3))) ≤ T'.pl.psi0 2 := by
      rw [hψ]; exact mul_le_mul hθlo (hcub2.trans hcub) (by positivity) (by positivity)
    refine le_trans ?_ hψlo
    have hP12 : (1e8 : ℝ) ≤ T.pl.gaugeJ Cn 1 ^ (1 / 2 : ℝ) := by
      have : (1e8 : ℝ) = (1e16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      rw [this]; exact Real.rpow_le_rpow (by norm_num) hP16 (by norm_num)
    have hN3 : T.pl.N 1 ^ ((T.pl.P 1).β / 3) ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 2) :=
      Real.rpow_le_rpow_of_exponent_le hNk1.le (by linarith)
    have hN3pos : 0 < T.pl.N 1 ^ ((T.pl.P 1).β / 3) := Real.rpow_pos_of_pos hNk0 _
    have eN : T.pl.N 1 ^ (-((T.pl.P 1).β / 3)) = (T.pl.N 1 ^ ((T.pl.P 1).β / 3))⁻¹ :=
      Real.rpow_neg hNk0.le _
    rw [eN, inv_le_comm₀ (by positivity) (by positivity)]
    rw [mul_inv, mul_inv, inv_inv]
    have : (0.318 : ℝ)⁻¹ * (1 / 1520)⁻¹ ≤ 4780 := by norm_num
    calc (0.318 : ℝ)⁻¹ * ((1 / 1520)⁻¹ * T.pl.N 1 ^ ((T.pl.P 1).β / 3)) =
          ((0.318 : ℝ)⁻¹ * (1 / 1520)⁻¹) * T.pl.N 1 ^ ((T.pl.P 1).β / 3) := by ring
      _ ≤ 4780 * T.pl.N 1 ^ ((T.pl.P 1).β / 2) := mul_le_mul this hN3 hN3pos.le (by norm_num)
      _ ≤ T.pl.gaugeJ Cn 1 ^ (1 / 2 : ℝ) * T.pl.N 1 ^ ((T.pl.P 1).β / 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) hNb.le
      _ = T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.pl.gaugeJ Cn 1 ^ (1 / 2 : ℝ) := mul_comm _ _
  · have hFk : 1 / T.pl.gaugeJ Cn k ≤ T.pl.psi0 k := stepFactsR_suppliers_aux_psi0k_ge K hD hlogN4
    have hfl := sfR_adapt_aux_psi0next_floor pde K hD.state hκ hk2 pn hrun hpns hpa
        (Fk := 1 / T.pl.gaugeJ Cn k) (by positivity) hFk
    refine le_trans ?_ hfl
    have hNβ : 0 < T.pl.N k ^ (T.pl.P k).β := Real.rpow_pos_of_pos hNk0 _
    have e1 : (1 / T.pl.gaugeJ Cn k / (182.4 * T.pl.N k ^ (T.pl.P k).β)) =
        (182.4)⁻¹ * (T.pl.gaugeJ Cn k * T.pl.N k ^ (T.pl.P k).β)⁻¹ := by
      ring
    have e2 : (T.pl.gaugeJ Cn k * T.pl.N k ^ (T.pl.P k).β) ^ (-(1 / 2 : ℝ)) =
        (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.mul_rpow hP0.le hNβ.le, ← Real.rpow_mul hNk0.le]
      rw [show (T.pl.P k).β * (1 / 2 : ℝ) = (T.pl.P k).β / 2 by ring, mul_comm]
    rw [e1, Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_neg_one (T.pl.gaugeJ Cn k * T.pl.N k ^ (T.pl.P k).β),
      ← Real.rpow_mul (by positivity), show (-1 : ℝ) * (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, e2]
    have hc : (1 : ℝ) ≤ 52 * (182.4 : ℝ)⁻¹ ^ (1 / 2 : ℝ) := by cega
    have hpos : 0 < (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹ := by
      positivity
    calc (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹
        = 1 * (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ (52 * (182.4 : ℝ)⁻¹ ^ (1 / 2 : ℝ)) *
          (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hc hpos.le
      _ = 52 * ((182.4 : ℝ)⁻¹ ^ (1 / 2 : ℝ) *
          (T.pl.N k ^ ((T.pl.P k).β / 2) * T.pl.gaugeJ Cn k ^ (1 / 2 : ℝ))⁻¹) := by ring

/-- Under the stage hypotheses every landed angle `ψ₀(m)` is at most `1/100`. -/
theorem stepFactsR_suppliers_aux_psi0k_le (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext) :
    ∀ m, 1 ≤ m → m ≤ k → T.pl.psi0 m ≤ 1 / 100 := by
  have hB := hD.base
  have hψ1 : T.pl.psi0 1 ≤ 1 / 100 := by
    have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0 LayerParams.psi0
      rw [hB.steer1, hB.units1, hB.normalisation]
    rw [hψ]
    have hs : (1.414 : ℝ) ≤ Real.sqrt 2 := by cega
    have hθ : 0.45 / Real.sqrt 2 ≤ (0.32 : ℝ) := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hcube : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 / 46 := by cega
    calc 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤
          0.32 * (1 / 46) := mul_le_mul hθ hcube (by positivity) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  intro m hm1 hmk
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; exact hψ1
    · exact (hD.psi0Mono n hn (by omega)).trans (ih hn (by omega))

/-- The node offsets `N_k^(-2+3β_k)` fit under both margins of the step facts, the denominator
margin `sfRcDen · sfRDenFloor` and the rate margin `sfRcSig · sfRSigFloor`. -/
theorem stepFactsR_suppliers_aux_rho_compare
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed) (hZ : 0.00702 ≤ flatZ)
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k)) :
    T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ sfRcDen g b * sfRDenFloor T k pn (4 * T.pl.sigmaFlat k) ∧
    T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ sfRcSig g b * sfRSigFloor := by
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hk : 1 ≤ k := hSR.hk
  have hβ : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβ' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
  have hN1 : 1 < T.pl.N k := by
    by_contra h; push Not at h
    have : Real.log (T.pl.N k) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
    linarith [hlogN4 k hk le_rfl]
  obtain ⟨hP16, -⟩ := stepFactsR_suppliers_aux_P_big K hD hlogN4 k hk le_rfl
  set P := T.pl.gaugeJ Cn k
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hAbs := (hD.absRing k hk le_rfl).2.1
  have habs : T.pl.N k ^ (-(T.pl.P k).β) * P ≤ 1e-6 := hAbs.abs5R_drift.2.2.2
  have hgauge : P = Tower.gaugeP (Cn (T.pl.P k).β) (T.pl.N k) := rfl
  have hcden0 := sfR_cden_pos g b
  have hcsig0 := sfR_csig_pos g b
  have hcden : 1 / P ≤ sfRcDen g b := by
    have h := hAbs.abs9 _ hKfix.1
    rw [← hgauge] at h
    rw [div_le_iff₀ hP0]
    calc 1 = sfRcDen g b * (sfRcDen g b)⁻¹ := (mul_inv_cancel₀ hcden0.ne').symm
      _ ≤ sfRcDen g b * P := mul_le_mul_of_nonneg_left h hcden0.le
  have hcsig : 1 / P ≤ sfRcSig g b := by
    have h := hAbs.abs9 _ hKfix.2
    rw [← hgauge] at h
    rw [div_le_iff₀ hP0]
    calc 1 = sfRcSig g b * (sfRcSig g b)⁻¹ := (mul_inv_cancel₀ hcsig0.ne').symm
      _ ≤ sfRcSig g b * P := mul_le_mul_of_nonneg_left h hcsig0.le
  have hPeq : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq _ K T T' k c pn t₁ hrun hpns
  have hxeq : T'.pl.psi0 (k + 1) = pn.psi0 := by unfold Tower.TowerData.psi0; rw [hPeq]
  have hx := stepFactsR_suppliers_aux_psi0next_ge K hD hlogN4 pn hrun hpns hpa
  rw [hxeq] at hx
  have hx0 : 0 < pn.psi0 := lt_of_lt_of_le (by positivity) hx
  have hθ := sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf := hSR.Aflat_pos k le_rfl
  obtain ⟨-, -, hψhi⟩ := sfR_book_aux_psi_box hSR hκ _ K pn hrun hpns hpa (psiLo := 0)
      (psiHi := 1) (by positivity)
    ((sfR_book_aux_psiHi_09 hk hSR hκ).trans (by norm_num))
  have hx1 : pn.psi0 ≤ 1 / 100 := by
    rw [← hxeq]; exact hψhi.trans (sfR_book_aux_psiHi_exp hk hSR hκ)
  have hy := stepFactsR_suppliers_aux_psi0k_ge K hD hlogN4
  have hyeq : T.pl.psi0 k = (T.pl.P k).psi0 := rfl
  have hy0 : 0 < (T.pl.P k).psi0 := by rw [← hyeq]; exact lt_of_lt_of_le (by positivity) hy
  have hy1 : (T.pl.P k).psi0 ≤ 1 / 100 := hyeq ▸ stepFactsR_suppliers_aux_psi0k_le K hD k hk le_rfl
  have hy' : P ^ (-(1 : ℝ)) ≤ (T.pl.P k).psi0 := by
    rw [Real.rpow_neg_one, ← one_div, ← hyeq]; exact hy
  have heng := stepFactsR_suppliers_aux_rho_engine (c := sfRcDen g b) hN1 hβ hβ' hP1 hP16 habs
      hcden hx0 hy0 hx hy'
  have hσ : 0 < T.pl.sigmaFlat k := by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos k le_rfl))
  have hϖ : 0 < sfRVarpiLo T k pn := by
    unfold sfRVarpiLo; rw [hpns]
    have := sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
    have := hSR.Aflat_pos k le_rfl
    positivity
  have hr := stepFactsR_suppliers_aux_KD_over_varpi hSR hκ pn hpns hpa
  have hfl := stepFactsR_suppliers_aux_denFloor_lo T k pn hx0 hx1 hy0 hy1 hσ hϖ hr hZ
  refine ⟨heng.trans (mul_le_mul_of_nonneg_left hfl hcden0.le), ?_⟩
  unfold sfRSigFloor; rw [mul_one]
  have h1 : T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ T.pl.N k ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  have h2 : T.pl.N k ^ (-(1 : ℝ)) * P ≤ 1e-9 := hD.absTheta k hk le_rfl
  have h3 : T.pl.N k ^ (-(1 : ℝ)) ≤ 1 / P := by rw [le_div_iff₀ hP0]; linarith
  exact h1.trans (h3.trans hcsig)

end Chain
end Tower
end EulerBlowup.Ring
