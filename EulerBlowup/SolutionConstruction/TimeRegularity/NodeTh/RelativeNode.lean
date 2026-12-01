/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite

public import EulerBlowup.SolutionConstruction.TimeRegularity.SteerRows
import CAS.CEGA
public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

/-!
# Rows of the relative node position

`nodeRel_rows_zero` gives rows of order `1` of the relative node position `nodeRel m` at level
zero, pinned after `t_m` and growing before it, with crude bounds: its first derivative on each
open stage is at most `Kn Snd` after `t_m` and `Kn SndGrow` before
(`nodeRel_rows_zero_s_pr_1_aux_core`). The frequency ladder `N_n² ≤ N_(n+1)` makes the tail sums of
`N_l⁻¹` geometric (`nodeRel_rows_zero_s_pr_1_aux_tailsum`). The last lemmas start the rows of the
older swirl with lower bounds on `Aflat` and `varpiS` and the bound of the powers of an older layer
rate by `CΘ Ufan a` (`nodeTh_rows_ring_s_unq_4_aux_rateFanU`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The frequency ladder: `N_n² ≤ N_(n+1)`, `N` is monotone, and `N_n ≥ 2`. -/
private theorem nodeRel_rows_zero_s_pr_1_aux_ladder (NStar Cr Cg : ℝ → ℝ)
    {pde : Tower.PDEIface g κc Pr}
    {Kop : (R2 → ℝ) → R2 → R2}
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde Kop NStar Cr Cg b T) :
    100 ≤ Real.log (T.pl.N 1) ∧
    (∀ n, 1 ≤ n → 2 * Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1))) ∧
    (∀ n, 1 ≤ T.pl.N n) ∧
    (∀ l m, 1 ≤ l → l ≤ m → Real.log (T.pl.N l) ≤ Real.log (T.pl.N m)) ∧
    (∀ n, T.pl.N n ^ 2 ≤ T.pl.N (n + 1)) ∧
    (∀ l m, l ≤ m → T.pl.N l ≤ T.pl.N m) ∧
    (∀ n, 2 ≤ T.pl.N n) ∧ (∀ n, 0 < T.pl.N n) := by
  obtain ⟨h100, hdbl, hone, hmono, hsq, hNm⟩ :=
    junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hpos : ∀ n, 0 < T.pl.N n := fun n ↦ one_pos.trans_le (hone n)
  refine ⟨h100, hdbl, hone, hmono, hsq, hNm, fun n ↦ ?_, hpos⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hbase := (hT.state 1 le_rfl).1.S7_base
    have hN0 := hT.base.N0_ge
    have h316 : (316 : ℝ) ≤ Real.sqrt (κc * T.pl.base.A0) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hN0eq : T.pl.N 0 = T.pl.base.N0 := by unfold Tower.TowerData.N; rw [ite_eq_left rfl]
    rw [hN0eq]; linarith
  · have h2 := Real.exp_le_exp.2 (h100.trans (hmono 1 n le_rfl hn))
    rw [Real.exp_log (hpos n)] at h2
    linarith [Real.add_one_le_exp (100 : ℝ)]

/-- For `2 N_l ≤ N_(l+1)`, `∑_(a ≤ l < c) N_l⁻¹ ≤ 2 N_a⁻¹ - 2 N_c⁻¹`. -/
private theorem nodeRel_rows_zero_s_pr_1_aux_tailsum (N : ℕ → ℝ) (hpos : ∀ l, 0 < N l)
    (hdbl : ∀ l, 2 * N l ≤ N (l + 1)) (a : ℕ) :
    ∀ c, a ≤ c → ∑ l ∈ Finset.Ico a c, (N l)⁻¹ ≤ 2 * (N a)⁻¹ - 2 * (N c)⁻¹ := by
  intro c hac
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hc ih =>
    rw [Finset.sum_Ico_succ_top hc]
    have h1 : 2 * (N (c + 1))⁻¹ ≤ (N c)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (hpos _), inv_mul_eq_div, le_div_iff₀ (hpos c)]
      exact hdbl c
    linarith

/-- `|V δ - V 0| ≤ C |δ|` when `|DV| ≤ C` on the closed ball of radius `r ≥ |δ|`. -/
private theorem nodeRel_rows_zero_s_pr_1_aux_inc_of_grad (V : R2 → R2) {r C : ℝ} (δ : R2)
    (h : ∀ x ∈ Metric.closedBall (0 : R2) r, DifferentiableAt ℝ V x ∧ ‖fderiv ℝ V x‖ ≤ C)
    (hδ : ‖δ‖ ≤ r) :
    ‖V δ - V 0‖ ≤ C * ‖δ‖ := by
  have hr : 0 ≤ r := (norm_nonneg δ).trans hδ
  have h0 : (0 : R2) ∈ Metric.closedBall (0 : R2) r := Metric.mem_closedBall_self hr
  have hδ' : δ ∈ Metric.closedBall (0 : R2) r := by rw [mem_closedBall_zero_iff]; exact hδ
  have := (convex_closedBall (0 : R2) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x hx ↦ (h x hx).1) (fun x hx ↦ (h x hx).2) h0 hδ'
  simpa using this

/-- The scales `LvPin`, `SndGrow`, `LvGrow` at level `0` are at most `D N_m⁻¹`, ordered as the node
rows need. -/
private theorem nodeRel_rows_zero_s_pr_1_aux_letters (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m, 1 ≤ m →
      1 ≤ T.gaugeL Cg m ∧ T.gaugeL Cg m ^ 2 ≤ envU Cg T 0 m ∧ 1 ≤ envU Cg T 0 m ∧ 1 ≤ Rnd Cg T 0 m ∧
      0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) ∧
      (T.pl.N (m + 1))⁻¹ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ∧
      LvPin Cg T m ≤ D * (T.pl.N m)⁻¹ ∧ SndGrow Cg T 0 m ≤ D * (T.pl.N m)⁻¹ ∧
      LvGrow Cg T m ≤ SndGrow Cg T 0 m ∧ T.gaugeL Cg m * LvGrow Cg T m ≤ SndGrow Cg T 0 m ∧
      0 ≤ LvPin Cg T m ∧
      T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
  obtain ⟨h100, _, hone, hlmono, hsq, _, _, hNpos⟩ :=
    nodeRel_rows_zero_s_pr_1_aux_ladder NStar Cr Cg T hT
  obtain ⟨Cσ, hCσ1, hσ⟩ := sigmaFlat_le_pow NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  have hNm : ∀ m, 1 ≤ m → T.pl.N m = (T.pl.P m).N := fun m hm ↦ by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβ : ∀ m, 1 ≤ m → 0 < (T.pl.P m).β ∧ (T.pl.P m).β ≤ 1 / 80 :=
    fun m _ ↦ ⟨(T.pl.P m).β_pos, (T.pl.P m).β_le⟩
  have hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m) := fun m hm ↦ by
    have := hlmono 1 m le_rfl hm; linarith
  have hG1 : ∀ m, 1 ≤ m → 1 ≤ T.gaugeL Cg m := fun m hm ↦ by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    exact Real.one_le_rpow (hlog1 m hm) (hΘ.cg _ (hβ m hm).1).le
  have hGroom : ∀ m, 1 ≤ m → T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := fun m hm ↦ by
    have hthr : SolutionConstruction.NthrReg Pr Cg (T.pl.P m).β ≤ T.pl.N m :=
      (hΘ.nreg _ (hβ m hm).1).trans (hT.thresholds m hm)
    have h := (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P m).β (T.pl.N m) (hβ m hm).1 hthr).2
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]; exact h
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  set Cψ : ℝ := max 1 (T.pl.psi0 1)
  have hψ : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ Cψ :=
    psi0_succ_le_max_ring NStar Cr Cg T hT
  have hCψ1 : 1 ≤ Cψ := le_max_left _ _
  have hA1 : 1 ≤ 1 + Cψ * Cσ := by nlinarith [hCψ1, hCσ1]
  have hA0 : 0 ≤ 1 + Cψ * Cσ := zero_le_one.trans hA1
  refine ⟨Cσ * (1 + Cψ * Cσ), one_le_mul_of_one_le_of_one_le hCσ1 hA1, fun m hm ↦ ?_⟩
  have hN0 := hNpos m
  have hN1 := hone m
  have hβ0 := (hβ m hm).1
  have hβ1 := (hβ m hm).2
  have hGm := hG1 m hm
  have hGr := hGroom m hm
  have hG0 : 0 ≤ T.gaugeL Cg m := zero_le_one.trans hGm
  have hE : 2 * Cg (T.pl.P m).β ≤ SolutionConstruction.EregS7 Pr Cg 0 (T.pl.P m).β :=
    nodeRel_rows_zero_s_pr_1_aux_Ereg_ge (Pr := Pr) Cg 0 _ (hΘ.cg _ hβ0)
  have hK1 : 1 ≤ Layer.Kreg 0 (T.pl.P m).β := by
    unfold Layer.Kreg
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (Layer.kmaxβ (T.pl.P m).β)])
  have hN3 : 1 ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ (hone _)
  have hGE : T.gaugeL Cg m ^ 2 ≤
      Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg 0 (T.pl.P m).β := by
    unfold TowerData.gaugeL LayerParams.gauge; rw [← hNm m hm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hlog1 m hm])]
    exact Real.rpow_le_rpow_of_exponent_le (hlog1 m hm) (by push_cast; linarith)
  have hGenv : T.gaugeL Cg m ^ 2 ≤ envU Cg T 0 m := by
    unfold envU
    calc T.gaugeL Cg m ^ 2 = 1 * T.gaugeL Cg m ^ 2 * 1 := by ring
      _ ≤ Layer.Kreg 0 (T.pl.P m).β * Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg
          0 (T.pl.P m).β *
          T.pl.N (m - 1) ^ 3 :=
          mul_le_mul (mul_le_mul hK1 hGE (pow_nonneg hG0 2) (by linarith)) hN3 zero_le_one
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hlog1 m hm]) _))
  have hGsq : T.gaugeL Cg m ≤ T.gaugeL Cg m ^ 2 := by nlinarith
  have henv1 : 1 ≤ envU Cg T 0 m := hGm.trans (hGsq.trans hGenv)
  have hRnd := one_le_Rnd NStar Cr Cg T hT hΘ.cg 0 m hm
  have hRnd0 : 0 ≤ Rnd Cg T 0 m := zero_le_one.trans hRnd
  have henvR : envU Cg T 0 m ≤ Rnd Cg T 0 m := by
    unfold Rnd
    have hψσ : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m :=
      mul_nonneg (hFS.pos m).1.le (Real.sqrt_nonneg _)
    linarith
  have hρ0 : 0 ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) := Real.rpow_nonneg hN0.le _
  have hinv : (T.pl.N (m + 1))⁻¹ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := by
    have h1 : (T.pl.N (m + 1))⁻¹ ≤ (T.pl.N m ^ 2)⁻¹ := by
      rw [inv_le_inv₀ (hNpos _) (by positivity)]; exact hsq m
    have h2 : (T.pl.N m ^ 2)⁻¹ = T.pl.N m ^ (-(2 : ℝ)) := by norm_num
    have h3 : T.pl.N m ^ (-(2 : ℝ)) ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (T.pl.N (m + 1))⁻¹ ≤ T.pl.N m ^ (-(2 : ℝ)) := h1.trans h2.le
      _ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * 1 := by rw [mul_one]; exact h3
      _ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m := mul_le_mul_of_nonneg_left hGm hρ0
  have hσm := hσ m hm
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := Real.sqrt_nonneg _
  have hinvm : (T.pl.N m)⁻¹ = T.pl.N m ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hN0.le, Real.rpow_one]
  have hLvPin : LvPin Cg T m ≤ Cσ * (T.pl.N m)⁻¹ := by
    unfold LvPin
    have h1 : T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        (Cσ * T.pl.N m ^ (T.pl.P m).β) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.pl.N m ^
          ((T.pl.P m).β / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hσm (Real.rpow_nonneg hN0.le _)) hGr hG0
        (mul_nonneg (by linarith [hone m, Real.rpow_nonneg hN0.le (T.pl.P m).β])
          (Real.rpow_nonneg hN0.le _))
    have h2 : (Cσ * T.pl.N m ^ (T.pl.P m).β) * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.pl.N m ^
        ((T.pl.P m).β / 4) =
        Cσ * T.pl.N m ^ (-2 + 3 * (T.pl.P m).β) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
    have h3 : T.pl.N m ^ (-2 + 3 * (T.pl.P m).β) ≤ T.pl.N m ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rw [hinvm]
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by linarith)))
  have hkey : ∀ e₂ e₃ : ℝ, Rnd Cg T 0 m * T.pl.N m ^ e₂ * (T.pl.N m ^ e₃ * T.gaugeL Cg m ^ 2) =
      Rnd Cg T 0 m * T.pl.N m ^ (e₂ + e₃) * T.gaugeL Cg m ^ 2 := fun e₂ e₃ ↦ by
        rw [Real.rpow_add hN0]; ring
  have hSG : SndGrow Cg T 0 m = RndGrow Cg T 0 m * LvGrow Cg T m := by
    unfold SndGrow RndGrow LvGrow
    rw [hkey]; ring_nf
  have hRG : Rnd Cg T 0 m ≤ RndGrow Cg T 0 m := by
    unfold RndGrow
    exact le_mul_of_one_le_right hRnd0 (Real.one_le_rpow hN1 (by positivity))
  have hLG0 : 0 ≤ LvGrow Cg T m := by unfold LvGrow; positivity
  have hGRG : T.gaugeL Cg m ≤ RndGrow Cg T 0 m := hGsq.trans (hGenv.trans (henvR.trans hRG))
  have hLS : LvGrow Cg T m ≤ SndGrow Cg T 0 m := by
    rw [hSG]; exact le_mul_of_one_le_left hLG0 (hGm.trans hGRG)
  have hGLS : T.gaugeL Cg m * LvGrow Cg T m ≤ SndGrow Cg T 0 m := by
    rw [hSG]; exact mul_le_mul_of_nonneg_right hGRG hLG0
  have hLvPin0 : 0 ≤ LvPin Cg T m := by unfold LvPin; positivity
  have hU : envU Cg T 0 m ≤ T.pl.N m ^ ((T.pl.P m).β / 8) :=
    (envU_gaugeL_le_rpow_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.cg hΘ.crle hone hlog1 0
      m hm (Nat.zero_le _)).1
  have hRndN : Rnd Cg T 0 m ≤ (1 + Cψ * Cσ) * T.pl.N m ^ (T.pl.P m).β := by
    unfold Rnd
    have h1 : envU Cg T 0 m ≤ T.pl.N m ^ (T.pl.P m).β :=
      hU.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have h2 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Cψ * Cσ * T.pl.N m ^ (T.pl.P m).β := by
      calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ Cψ * (Cσ * T.pl.N m ^ (T.pl.P m).β) :=
            mul_le_mul (hψ m hm).2 hσm hσ0 (zero_le_one.trans hCψ1)
        _ = Cψ * Cσ * T.pl.N m ^ (T.pl.P m).β := by ring
    linarith
  have hRGle : RndGrow Cg T 0 m ≤ Rnd Cg T 0 m * T.pl.N m ^ (T.pl.P m).β := by
    unfold RndGrow
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hRnd0
  have hSGD : SndGrow Cg T 0 m ≤ Cσ * (1 + Cψ * Cσ) * (T.pl.N m)⁻¹ := by
    rw [hSG, hinvm]
    have h1 : RndGrow Cg T 0 m ≤ (1 + Cψ * Cσ) * T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^
        (T.pl.P m).β :=
      hRGle.trans (mul_le_mul_of_nonneg_right hRndN (Real.rpow_nonneg hN0.le _))
    have h2 : LvGrow Cg T m ≤ T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) := by
      unfold LvGrow
      have h21 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
          T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.N m ^ ((T.pl.P m).β / 4)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 hGr 2) hρ0
      have h22 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * (T.pl.N m ^ ((T.pl.P m).β / 4)) ^ 2 =
          T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]; push_cast; ring_nf
      exact h21.trans h22.le
    have h3 : RndGrow Cg T 0 m * LvGrow Cg T m ≤
        ((1 + Cψ * Cσ) * T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (T.pl.P m).β) * T.pl.N m ^
          (-2 + 5 / 2 * (T.pl.P m).β) :=
      mul_le_mul h1 h2 hLG0 (by positivity)
    have h4 : ((1 + Cψ * Cσ) * T.pl.N m ^ (T.pl.P m).β * T.pl.N m ^ (T.pl.P m).β) * T.pl.N m ^
        (-2 + 5 / 2 * (T.pl.P m).β) =
        (1 + Cψ * Cσ) * T.pl.N m ^ (-2 + 9 / 2 * (T.pl.P m).β) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
    have h5 : T.pl.N m ^ (-2 + 9 / 2 * (T.pl.P m).β) ≤ T.pl.N m ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc RndGrow Cg T 0 m * LvGrow Cg T m ≤ _ := h3
      _ = (1 + Cψ * Cσ) * T.pl.N m ^ (-2 + 9 / 2 * (T.pl.P m).β) := h4
      _ ≤ (1 + Cψ * Cσ) * T.pl.N m ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left h5 hA0
      _ ≤ Cσ * (1 + Cψ * Cσ) * T.pl.N m ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA0 hCσ1) (Real.rpow_nonneg hN0.le _)
  have hLvPinD : LvPin Cg T m ≤ Cσ * (1 + Cψ * Cσ) * (T.pl.N m)⁻¹ :=
    hLvPin.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hCσ1) hA1)
      (inv_nonneg.2 hN0.le))
  have hrad : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
    have h1 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
        T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) :=
          mul_le_mul_of_nonneg_left hGr hρ0
    have h2 : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.pl.N m ^ ((T.pl.P m).β / 4) =
        T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have h3 : 0 ≤ T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β) := Real.rpow_nonneg hN0.le _
    linarith [h1, h2.le]
  exact ⟨hGm, hGenv, henv1, hRnd, hρ0, hinv, hLvPinD, hSGD, hLS, hGLS, hLvPin0, hrad⟩

set_option maxHeartbeats 800000 in
-- 286647 heartbeats: 14 `omega`, 4 `nlinarith`, 7 `linarith`; 167-line proof, 17-line statement
/-- The first derivative of `nodeRel m` on each open stage is at most `Kn Snd` after `t_m` and
`Kn SndGrow` before it. -/
private theorem nodeRel_rows_zero_s_pr_1_aux_core (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (Kv : ℝ) (hKv1 : 1 ≤ Kv) (hnv : ∀ l, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l))
    (Kg : ℝ) (hKg0 : 0 ≤ Kg) (hgrad : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2) :
    ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ i : ℕ, m ≤ i + 1 → ∀ s ∈ Ioo (T.pl.t i) (T.pl.t (i + 1)),
      (T.pl.t m ≤ s → ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m))
        s‖ ≤ Kn * Snd Cg T 0 m) ∧
      (s < T.pl.t m → ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
        Kn * SndGrow Cg T 0 m) := by
  classical
  obtain ⟨D, hD1, hL⟩ := nodeRel_rows_zero_s_pr_1_aux_letters NStar Cr Cg K hK χ₀ hχ η T hT hΘ
  obtain ⟨_, _, hone, _, hsq, _, htwo, hNpos⟩ :=
    nodeRel_rows_zero_s_pr_1_aux_ladder NStar Cr Cg T hT
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  obtain ⟨_, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have hnear := (node_near_ring NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg T hT).2
  have hKv0 : 0 ≤ Kv := zero_le_one.trans hKv1
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  refine ⟨Kg + Kv + 2 * Kv * D + 1, by nlinarith, ?_⟩
  intro m hm i hmi s hs
  have htIn : T.pl.tIn m = T.pl.t (m - 1) := rfl
  have hti0 : 0 ≤ T.pl.t i := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hs0 : 0 ≤ s := hti0.trans hs.1.le
  have hsT : s < T.pl.Tstar := hs.2.trans (htT (i + 1))
  have hsIco : s ∈ Ico 0 T.pl.Tstar := ⟨hs0, hsT⟩
  have htIn0 : 0 ≤ T.pl.tIn m := by rw [htIn, ← ht0]; exact hsm.monotone (Nat.zero_le _)
  have htInlt : T.pl.tIn m < s := lt_of_le_of_lt (by rw [htIn]; exact hsm.monotone (by omega)) hs.1
  obtain ⟨hNK, hst⟩ : T.NodeKinematics i (T.pl.t (i + 1)) ∧ T.SteerAlongRun η (T.pl.t (i + 1)) := by
    rcases Nat.eq_zero_or_pos i with h0 | hi
    · subst h0; obtain ⟨c, hr⟩ := hT.run0; exact ⟨hr.nodeKin, hr.steering⟩
    · obtain ⟨_, hr⟩ := hT.run i hi; exact ⟨hr.nodeKin, hr.steering⟩
  have hder := nodeRel_deriv_bound_s_pot_6_aux_stage_deriv T i m hmi hNK htIn0 htInlt.le hs.2
  have hderiv : iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s =
      T.Vlt m s (T.nodeRel m s) - ∑ l ∈ Finset.range (i + 2),
        (if T.pl.tIn l ≤ s then T.cwt l s • T.pl.uL l s 0 else 0) := by
    rw [iteratedDerivWithin_one, hder.derivWithin (uniqueDiffOn_Ici _ s htInlt.le)]
  have hcs := nodeRel_deriv_bound_s_pot_6_aux_centre_split T i i le_rfl (s := s)
    (fun l hl ↦ (show T.pl.t (l - 1) ≤ T.pl.t i from hsm.monotone (by omega)).trans hs.1.le)
    (fun l hl h ↦ by
      have : T.pl.t (i + 1) ≤ T.pl.t (l - 1) := hsm.monotone (by omega)
      exact absurd (lt_of_lt_of_le hs.2 this) (not_lt.2 h))
  have hsteer0 : T.vSt s (T.xc s) = 0 := by
    have hx : ‖T.xc s‖ ≤ g.r₀ / 2 := (hnear s hsIco).1.trans (by linarith [g.r₀_pos])
    rw [(hst.2 s ⟨hs0, hs.2.le⟩).1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hst.1 T.xc T.pl.ψ s hx).2.1
  have hV0 : T.Vlt m s 0 = ∑ l ∈ Finset.range m, T.pl.uL l s 0 := by
    unfold Tower.TowerData.Vlt Tower.TowerData.vStS
    rw [add_zero, hsteer0, zero_add]
  have hcw : ∀ l, l < m → T.cwt l s = 1 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hl1
    · subst h0; unfold Tower.TowerData.cwt; simp
    · exact cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT l hl1 s
          ((hsm.monotone (by omega : l ≤ i)).trans hs.1.le) hsT
  have hsplit : ∑ l ∈ Finset.range (i + 2), T.cwt l s • T.pl.uL l s 0 =
      ∑ l ∈ Finset.range m, T.pl.uL l s 0 + ∑ l ∈ Finset.Ico m (i + 2),
        T.cwt l s • T.pl.uL l s 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ i + 2 by omega)]
    congr 1
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hcw l (Finset.mem_range.1 hl), one_smul]
  have hval : iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s =
      (T.Vlt m s (T.nodeRel m s) - T.Vlt m s 0) - ∑ l ∈ Finset.Ico m (i + 2),
        T.cwt l s • T.pl.uL l s 0 := by
    rw [hderiv, hcs, hsplit, hV0]; abel
  obtain ⟨hGm, hGenv, henv1, _, hρ0, hinv, _, -, hLS, hGLS, hLvP0, hrad⟩ := hL m hm
  have hG0 : 0 ≤ T.gaugeL Cg m := zero_le_one.trans hGm
  have hdist : ‖T.nodeRel m s‖ ≤ T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m :=
    ((hT.state (i + 1) (by omega)).2.Lnode m hm hmi).dist s ⟨htInlt.le, hs.2.le⟩
  have hbg : ‖T.Vlt m s (T.nodeRel m s) - T.Vlt m s 0‖ ≤
      Kg * T.gaugeL Cg m ^ 2 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) :=
    (nodeRel_rows_zero_s_pr_1_aux_inc_of_grad (T.Vlt m s) (T.nodeRel m s)
      (hgrad m hm s hsIco htInlt.le) (hdist.trans hrad)).trans
      (mul_le_mul_of_nonneg_left hdist (mul_nonneg hKg0 (pow_nonneg hG0 2)))
  have hsite : ∀ l ∈ Finset.Ico m (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ ≤
      (if T.pl.t l ≤ s then Kv * LvPin Cg T l else Kv * SndGrow Cg T 0 l) := by
    intro l hl
    have hl1 : 1 ≤ l := le_trans hm (Finset.mem_Ico.1 hl).1
    have hli : l ≤ i + 1 := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hl).2
    have htl : T.pl.tIn l < s :=
      lt_of_le_of_lt (show T.pl.t (l - 1) ≤ T.pl.t i from hsm.monotone (by omega)) hs.1
    obtain ⟨hp, hg⟩ := hnv l hl1 s hsIco htl
    split_ifs with h
    · exact hp h
    · exact hg (lt_of_not_ge h)
  have htail : ∀ l ∈ Finset.Ico (m + 1) (i + 2),
      (if T.pl.t l ≤ s then Kv * LvPin Cg T l else Kv * SndGrow Cg T 0 l) ≤
        Kv * D * (T.pl.N l)⁻¹ := by
    intro l hl
    have hl1 : 1 ≤ l := by have := (Finset.mem_Ico.1 hl).1; omega
    obtain ⟨-, -, -, -, -, -, hP, hG, -, -⟩ := hL l hl1
    split_ifs
    · calc Kv * LvPin Cg T l ≤ Kv * (D * (T.pl.N l)⁻¹) := mul_le_mul_of_nonneg_left hP hKv0
        _ = _ := by ring
    · calc Kv * SndGrow Cg T 0 l ≤ Kv * (D * (T.pl.N l)⁻¹) := mul_le_mul_of_nonneg_left hG hKv0
        _ = _ := by ring
  have htailsum : ∑ l ∈ Finset.Ico (m + 1) (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ ≤
      2 * Kv * D * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) := by
    have h1 : ∑ l ∈ Finset.Ico (m + 1) (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ ≤
        ∑ l ∈ Finset.Ico (m + 1) (i + 2), Kv * D * (T.pl.N l)⁻¹ :=
      Finset.sum_le_sum fun l hl ↦
        (hsite l (Finset.Ico_subset_Ico_left (Nat.le_succ m) hl)).trans (htail l hl)
    have h2 : ∑ l ∈ Finset.Ico (m + 1) (i + 2), Kv * D * (T.pl.N l)⁻¹ =
        Kv * D * ∑ l ∈ Finset.Ico (m + 1) (i + 2), (T.pl.N l)⁻¹ := by rw [Finset.mul_sum]
    have h3 := nodeRel_rows_zero_s_pr_1_aux_tailsum T.pl.N hNpos (fun l ↦ by
      nlinarith [hsq l, htwo l, hone l]) (m + 1) (i + 2) (by omega)
    have h4 : ∑ l ∈ Finset.Ico (m + 1) (i + 2), (T.pl.N l)⁻¹ ≤
        2 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m) := by
      have : 0 ≤ 2 * (T.pl.N (i + 2))⁻¹ := by have := hNpos (i + 2); positivity
      linarith [hinv]
    rw [h2] at h1
    refine h1.trans ?_
    have hKD : 0 ≤ Kv * D := mul_nonneg hKv0 hD0
    calc Kv * D * ∑ l ∈ Finset.Ico (m + 1) (i + 2), (T.pl.N l)⁻¹
        ≤ Kv * D * (2 * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m)) :=
          mul_le_mul_of_nonneg_left h4 hKD
      _ = _ := by ring
  have hnorm : ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
      ‖T.Vlt m s (T.nodeRel m s) - T.Vlt m s 0‖ + ∑ l ∈ Finset.Ico m (i + 2),
        ‖T.cwt l s • T.pl.uL l s 0‖ := by
    rw [hval]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have hIco : ∑ l ∈ Finset.Ico m (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ =
      ‖T.cwt m s • T.pl.uL m s 0‖ + ∑ l ∈ Finset.Ico (m + 1) (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  set ρ : ℝ := T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)
  set G : ℝ := T.gaugeL Cg m
  have hρG0 : 0 ≤ ρ * G := mul_nonneg hρ0 hG0
  constructor
  · intro hpark
    have hown : ‖T.cwt m s • T.pl.uL m s 0‖ ≤ Kv * LvPin Cg T m := by grind
    have hSnd : Snd Cg T 0 m = envU Cg T 0 m * ρ * G + LvPin Cg T m := by rfl
    rw [hSnd]
    have h1 : Kg * G ^ 2 * (ρ * G) ≤ Kg * (envU Cg T 0 m * ρ * G) := by
      have : G ^ 2 * (ρ * G) ≤ envU Cg T 0 m * (ρ * G) := mul_le_mul_of_nonneg_right hGenv hρG0
      calc Kg * G ^ 2 * (ρ * G) = Kg * (G ^ 2 * (ρ * G)) := by ring
        _ ≤ Kg * (envU Cg T 0 m * (ρ * G)) := mul_le_mul_of_nonneg_left this hKg0
        _ = _ := by ring
    have h2 : 2 * Kv * D * (ρ * G) ≤ 2 * Kv * D * (envU Cg T 0 m * ρ * G) := by
      have : ρ * G ≤ envU Cg T 0 m * (ρ * G) := le_mul_of_one_le_left hρG0 henv1
      calc 2 * Kv * D * (ρ * G) ≤ 2 * Kv * D * (envU Cg T 0 m * (ρ * G)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have hE0 : 0 ≤ envU Cg T 0 m * ρ * G := by positivity
    calc ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s‖
        ≤ Kg * G ^ 2 * (ρ * G) + (Kv * LvPin Cg T m + 2 * Kv * D * (ρ * G)) := by linarith
      _ ≤ Kg * (envU Cg T 0 m * ρ * G) +
          (Kv * LvPin Cg T m + 2 * Kv * D * (envU Cg T 0 m * ρ * G)) := by
          linarith
      _ ≤ (Kg + Kv + 2 * Kv * D + 1) * (envU Cg T 0 m * ρ * G + LvPin Cg T m) := by
          have a1 : 0 ≤ Kg * LvPin Cg T m := mul_nonneg hKg0 hLvP0
          have a2 : 0 ≤ Kv * (envU Cg T 0 m * ρ * G) := mul_nonneg hKv0 hE0
          have a3 : 0 ≤ 2 * Kv * D * LvPin Cg T m := by positivity
          nlinarith [a1, a2, a3, hE0, hLvP0]
  · intro hgrow
    have hmi' : m = i + 1 := by
      by_contra h
      have : T.pl.t m ≤ T.pl.t i := hsm.monotone (by omega)
      linarith [hs.1]
    have hown : ‖T.cwt m s • T.pl.uL m s 0‖ ≤ Kv * SndGrow Cg T 0 m := by grind
    have hempty : ∑ l ∈ Finset.Ico (m + 1) (i + 2), ‖T.cwt l s • T.pl.uL l s 0‖ = 0 := by cas
    have hLG : LvGrow Cg T m = ρ * G ^ 2 := by unfold LvGrow; rfl
    have hS0 : 0 ≤ SndGrow Cg T 0 m := le_trans (by rw [hLG]; positivity) hLS
    have h1 : Kg * G ^ 2 * (ρ * G) ≤ Kg * SndGrow Cg T 0 m := by
      calc Kg * G ^ 2 * (ρ * G) = Kg * (G * LvGrow Cg T m) := by rw [hLG]; ring
        _ ≤ Kg * SndGrow Cg T 0 m := mul_le_mul_of_nonneg_left hGLS hKg0
    calc ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) s‖
        ≤ Kg * G ^ 2 * (ρ * G) + (Kv * SndGrow Cg T 0 m + 0) := by linarith
      _ ≤ Kg * SndGrow Cg T 0 m + Kv * SndGrow Cg T 0 m := by linarith [h1]
      _ ≤ (Kg + Kv + 2 * Kv * D + 1) * SndGrow Cg T 0 m := by
          have a1 : 0 ≤ (2 * Kv * D + 1) * SndGrow Cg T 0 m := by positivity
          nlinarith [a1]

/-- Rows of order `1` of the relative node position, pinned after `t_m` and growing before it, with
crude bounds. -/
theorem nodeRel_rows_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hnodeVel0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ l, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l))
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2) :
    (∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T 0 m) * (Kn * Rnd Cg T 0 m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T 0 m) * (Kn * RndGrow Cg T 0 m) ^ (j' - 1))) ∧
    (∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ 0 + 1 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C) := by
  classical
  obtain ⟨Kv, hKv1, hnv⟩ := hnodeVel0
  obtain ⟨Kg, hKg0, hgrad⟩ := hgrad0
  obtain ⟨Kn, hKn1, hcore⟩ :=
    nodeRel_rows_zero_s_pr_1_aux_core NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kv hKv1 hnv Kg hKg0 hgrad
  have hred := fun k (hk : 1 ≤ k) ↦ (hT.state k hk).1
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    (hred (c + 1) (by omega)).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have ht0 : T.pl.t 0 = 0 := (hred 1 le_rfl).t_zero
  obtain ⟨hbdd, htT, -⟩ := Tstar_finite NStar Cr Cg T hT
  have htIn0 : ∀ m, 0 ≤ T.pl.tIn m := fun m ↦ by
    change 0 ≤ T.pl.t (m - 1); rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hαS : ∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (T.nodeRel m) (Ico (T.pl.tIn m) T.pl.Tstar) := fun m _ ↦
    ((hΘ.node m).mono fun u hu ↦ ⟨And.left hu, And.right hu⟩).sub (hΘ.xc.mono fun u hu ↦
      ⟨(htIn0 m).trans hu.1, hu.2⟩)
  have hP : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m))
        t‖ ≤ Kn * Snd Cg T 0 m) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin 1 (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        Kn * SndGrow Cg T 0 m) := by
    intro m hm t ht hmt
    constructor
    · intro hpark
      exact nodeRel_deriv_bound_s_pot_6_aux_coverFrom T hsm ht0 hbdd htT m m hm (Nat.le_succ m)
          (T.nodeRel m) (hαS m hm) 1
        (fun k hk s hs ↦ (hcore m hm k (by omega) s hs).1 ((hsm.monotone hk).trans hs.1.le)) t
          ht hpark
    · intro hgrow
      have htm : t ∈ Ico (T.pl.t (m - 1)) (T.pl.t m) := ⟨hmt, hgrow⟩
      exact nodeRel_deriv_bound_s_pot_6_aux_coverOne T hsm htT m hm (T.nodeRel m) (hαS m hm) 1
        (fun s hs ↦
          (hcore m hm (m - 1) (by omega) s (by rwa [show m - 1 + 1 = m by omega])).2 hs.2) t htm
  refine ⟨⟨Kn, hKn1, fun m hm j' hj1 hj2 _ t ht hmt ↦ ?_⟩, fun m hm j' hj1 hj2 ↦ ?_⟩
  · obtain rfl : j' = 1 := by omega
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact hP m hm t ht hmt
  · obtain rfl : j' = 1 := by omega
    refine ⟨max (Kn * Snd Cg T 0 m) (Kn * SndGrow Cg T 0 m), fun t ht hmt ↦ ?_⟩
    rcases le_or_gt (T.pl.t m) t with h | h
    · exact ((hP m hm t ht hmt).1 h).trans (le_max_left _ _)
    · exact ((hP m hm t ht hmt).2 h).trans (le_max_right _ _)

/-- `Aflat (k + 1) ≥ 3.2 N_(k+1)^β`. -/
private theorem nodeTh_rows_ring_s_unq_4_aux_aflat_lower (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) : 3.2 * T.pl.N (k + 1) ^ (T.pl.P (k + 1)).β ≤ T.pl.Aflat (k + 1) := by
  obtain ⟨hSR, _⟩ := hT.state (k + 1) (by omega)
  obtain ⟨hlam, -, -⟩ := hT.params k hk
  obtain ⟨hlo, -⟩ := hlam
  set p : LayerParams := T.pl.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hNk : T.pl.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  have hNpos : 0 < N := by rw [hNdef]; unfold LayerParams.N; exact Real.exp_pos _
  have hm0pos : 0 < m0r + β := by linarith
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
    unfold LayerParams.thetaSeed
    rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
      rw [hNdef]; unfold LayerParams.N; rw [← Real.exp_mul, ← hβdef, ← hm0r]; congr 1; field_simp,
          ← Real.rpow_add hNpos]
    congr 1; ring
  have hramp : T.pl.ramp (k + 1) (T.pl.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.pl.N k := by
      simp only [TowerData.N, show k ≠ 0 by omega, ↓reduceIte]; unfold LayerParams.N;
          exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.pl.N k)⁻¹ ≤ T.pl.t (k + 1) - T.pl.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.pl.N k * (T.pl.N k)⁻¹ := by field_simp
      _ ≤ T.pl.N k * (T.pl.t (k + 1) - T.pl.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hseedpos : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
        (by unfold LayerParams.N; exact Real.exp_pos _) _
  have hTheta : N ^ (β - 1) ≤ |T.pl.Theta (k + 1) (T.pl.t (k + 1))| := by
    unfold TowerData.Theta
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, ← hexpΛ]
    exact mul_le_mul_of_nonneg_left (hlo.trans (le_abs_self _)) hseedpos.le
  have hW := (hSR.W3_stretch (k + 1) (by omega) le_rfl).1
  have hψ1 : T.pl.psi0 (k + 1) ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT k).trans (by norm_num)
  have hψpos : 0 < T.pl.psi0 (k + 1) :=
    ((SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1 k).1
  have hxiN : 3.2 ≤ ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖ := by nlinarith
  unfold TowerData.Aflat TowerData.Agrad TowerData.xi
  rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
  calc 3.2 * N ^ β = N ^ (β - 1) * (N * 3.2) := by
        rw [show N ^ β = N ^ (β - 1) * N ^ (1 : ℝ) by rw [← Real.rpow_add hNpos]; ring_nf,
            Real.rpow_one]; ring
    _ ≤ |T.pl.Theta (k + 1) (T.pl.t (k + 1))| * (N * ‖T.pl.xiN (k + 1) (T.pl.t (k + 1))‖) :=
        mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity) (abs_nonneg _)

/-- `varpiS lam ≥ 40 √(3.2 κc) N_(lam-1)^(β/2)` for `lam ≥ 3`. -/
private theorem nodeTh_rows_ring_s_unq_4_aux_varpi_lower (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (lam : ℕ) (hlam : 3 ≤ lam) :
    40 * Real.sqrt (3.2 * κc) * T.pl.N (lam - 1) ^ ((T.pl.P (lam - 1)).β / 2) ≤
      T.pl.varpiS lam := by
  have hκ := hT.kpos
  have h1 := varpiS_ge_ring NStar Cr Cg T hT lam (by omega)
  have h2 := nodeTh_rows_ring_s_unq_4_aux_aflat_lower NStar Cr Cg K hK χ₀ hχ η T hT
      (lam - 2) (by omega)
  rw [show lam - 2 + 1 = lam - 1 by omega] at h2
  have hN0 : 0 ≤ T.pl.N (lam - 1) := by
    simp only [TowerData.N, show lam - 1 ≠ 0 by omega, ↓reduceIte]; unfold LayerParams.N;
        exact (Real.exp_pos _).le
  have h3 : Real.sqrt (3.2 * κc) * T.pl.N (lam - 1) ^ ((T.pl.P (lam - 1)).β / 2) ≤
      Real.sqrt (T.pl.frakA (lam - 1)) := by
    have e : Real.sqrt (3.2 * κc) * T.pl.N (lam - 1) ^ ((T.pl.P (lam - 1)).β / 2) =
        Real.sqrt (κc * (3.2 * T.pl.N (lam - 1) ^ (T.pl.P (lam - 1)).β)) := by
      rw [show (T.pl.P (lam - 1)).β / 2 = (T.pl.P (lam - 1)).β * (1 / 2 : ℝ) by ring,
          Real.rpow_mul hN0, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 3.2 * κc)]
      congr 1; ring
    rw [e]; unfold TowerData.frakA
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hκ.le)
  linarith [mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 40)]

/-- `N_i^(aβ_i/2)` increases along the tower. -/
private theorem nodeTh_rows_ring_s_unq_4_aux_transfer (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (a i : ℕ) (hi : 1 ≤ i) : ∀ d : ℕ,
    T.pl.N i ^ ((a : ℝ) * (T.pl.P i).β / 2) ≤
      T.pl.N (i + d) ^ ((a : ℝ) * (T.pl.P (i + d)).β / 2) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hNe, hNp1, -, -, hprev, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle (i + (d + 1)) (by omega)
    rw [show i + (d + 1) - 1 = i + d by omega] at hprev hNp1
    have hN1 : 1 ≤ T.pl.N (i + (d + 1)) :=
      le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hβ := (T.pl.P (i + (d + 1))).β_pos
    have hβd := (T.pl.P (i + d)).β_le
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have he0 : 0 ≤ (a : ℝ) * (T.pl.P (i + d)).β / 2 := by have := (T.pl.P (i + d)).β_pos; positivity
    calc T.pl.N i ^ ((a : ℝ) * (T.pl.P i).β / 2) ≤
          T.pl.N (i + d) ^ ((a : ℝ) * (T.pl.P (i + d)).β / 2) := ih
      _ ≤ (T.pl.N (i + (d + 1)) ^ ((T.pl.P (i + (d + 1))).β / 4)) ^
          ((a : ℝ) * (T.pl.P (i + d)).β / 2) :=
          Real.rpow_le_rpow (by linarith) hprev he0
      _ = T.pl.N (i + (d + 1)) ^
          ((T.pl.P (i + (d + 1))).β / 4 * ((a : ℝ) * (T.pl.P (i + d)).β / 2)) := by
          rw [← Real.rpow_mul (by linarith)]
      _ ≤ T.pl.N (i + (d + 1)) ^ ((a : ℝ) * (T.pl.P (i + (d + 1))).β / 2) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          have : (T.pl.P (i + d)).β / 4 ≤ 1 := by linarith
          nlinarith [mul_nonneg ha0 hβ.le]

/-- Powers `V^a` of an older layer rate times `N_i^(β/8)` are at most `CΘ Ufan a`. -/
theorem nodeTh_rows_ring_s_unq_4_aux_rateFanU (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (j : ℕ) (Kv : ℝ) (hKv : 0 ≤ Kv) :
    ∃ CΘ : ℝ, 0 ≤ CΘ ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ i, 1 ≤ i → i < lam →
      ∀ V : ℝ, 0 ≤ V → V ≤ Kv * envU Cg T j i → ∀ a, 1 ≤ a → a ≤ j + 1 →
        V ^ a * T.pl.N i ^ ((T.pl.P i).β / 8) ≤ CΘ * T.pl.Ufan lam k a := by
  have hκ := hT.kpos
  obtain ⟨_, hϖmono, hpos, -, -, -, _, hown, -, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional j
  set l₁ : ℕ := max l₀ 2
  set c₀ : ℝ := 40 * Real.sqrt (3.2 * κc) with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
  set r : ℝ := max 1 (Kv / c₀)
  have hr1 : 1 ≤ r := le_max_left _ _
  set Cstr : ℝ := r ^ (j + 1) with hCstr
  set Cexc : ℝ := ∑ i ∈ Finset.range l₁, (max 1 (Kv * envU Cg T j i)) ^ (j + 1) * T.pl.N i ^
      ((T.pl.P i).β / 8) with hCexc
  have hNnn : ∀ i, 0 ≤ T.pl.N i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with h0 | hi
    · subst h0; simp only [TowerData.N, ↓reduceIte]; exact T.pl.base.N0_pos.le
    · simp only [TowerData.N, show i ≠ 0 by omega, ↓reduceIte]; unfold LayerParams.N;
          exact (Real.exp_pos _).le
  have hCexc0 : 0 ≤ Cexc := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (pow_nonneg (by positivity) _) (Real.rpow_nonneg (hNnn i) _)
  refine ⟨Cstr + Cexc, by positivity, ?_⟩
  intro k _ lam hlamk i hi1 hil V hV0 hV a ha1 haj
  have hlam1 : 1 ≤ lam := by omega
  have hU : T.pl.varpiS lam ^ a ≤ T.pl.Ufan lam k a := by
    have h2 := hown lam k a hlamk lam (Finset.mem_Icc.2 ⟨le_rfl, hlamk⟩)
    exact le_of_mul_le_mul_left h2 (hpos lam).1
  have hϖ0 := fanBridge_E_rows_s_unq_4_aux_varpi0 NStar Cr Cg K hK χ₀ hχ η T hT
  have hϖ1 : 1 ≤ T.pl.varpiS lam := hϖ0.trans (hϖmono 0 lam (Nat.zero_le _))
  have hU1 : 1 ≤ T.pl.Ufan lam k a := (one_le_pow₀ hϖ1).trans hU
  have hU0 : 0 ≤ T.pl.Ufan lam k a := zero_le_one.trans hU1
  have hVmax : V ≤ max 1 (Kv * envU Cg T j i) := hV.trans (le_max_right _ _)
  have hVa : V ^ a ≤ (max 1 (Kv * envU Cg T j i)) ^ (j + 1) :=
    (pow_le_pow_left₀ hV0 hVmax a).trans (pow_le_pow_right₀ (le_max_left _ _) haj)
  by_cases hil₁ : i < l₁
  · have hmem : i ∈ Finset.range l₁ := Finset.mem_range.2 hil₁
    have hterm : V ^ a * T.pl.N i ^ ((T.pl.P i).β / 8) ≤ Cexc := by
      calc V ^ a * T.pl.N i ^ ((T.pl.P i).β / 8) ≤ (max 1 (Kv * envU Cg T j i)) ^ (j + 1) *
            T.pl.N i ^ ((T.pl.P i).β / 8) :=
            mul_le_mul_of_nonneg_right hVa (Real.rpow_nonneg (hNnn i) _)
        _ ≤ Cexc := by
            rw [hCexc]
            exact Finset.single_le_sum (f := fun i' ↦
                (max 1 (Kv * envU Cg T j i')) ^ (j + 1) * T.pl.N i' ^ ((T.pl.P i').β / 8))
              (fun i' _ ↦ mul_nonneg (pow_nonneg (by positivity) _)
                (Real.rpow_nonneg (hNnn i') _)) hmem
    calc V ^ a * T.pl.N i ^ ((T.pl.P i).β / 8) ≤ Cexc := hterm
      _ ≤ (Cstr + Cexc) * 1 := by
        rw [mul_one]; linarith [pow_nonneg (zero_le_one.trans hr1) (j + 1)]
      _ ≤ (Cstr + Cexc) * T.pl.Ufan lam k a := mul_le_mul_of_nonneg_left hU1 (by positivity)
  · push Not at hil₁
    have hil₀ : l₀ ≤ i := le_trans (le_max_left _ _) hil₁
    have hi2 : 2 ≤ i := le_trans (le_max_right _ _) hil₁
    have hlam3 : 3 ≤ lam := by omega
    have hjm0 : j ≤ Tower.m0β (T.pl.P i).β := hl₀ i hil₀
    obtain ⟨hNe, _, -, -, -, hroom⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle i hi1
    set N : ℝ := T.pl.N i
    set β : ℝ := (T.pl.P i).β
    have hβ : 0 < β := (T.pl.P i).β_pos
    have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNpos : 0 < N := by linarith
    set eU : ℝ := max 1 (envU Cg T j i) with heU
    have heU1 : 1 ≤ eU := le_max_left _ _
    have heUm0 : eU ^ (Tower.m0β β + 1) ≤ N ^ (β / 8) := by
      rcases le_total 1 (envU Cg T j i) with h1 | h1
      · rw [heU, max_eq_right h1]
        have hr' := hroom j hjm0
        have hX : 0 < N ^ (13 / 8 * β) := Real.rpow_pos_of_pos hNpos _
        have h2 := mul_le_mul_of_nonneg_right hr' hX.le
        rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos] at h2
        have e1 : -(13 / 8 * β) + 13 / 8 * β = 0 := by ring
        have e2 : -(3 / 2 * β) + 13 / 8 * β = β / 8 := by ring
        rw [e1, Real.rpow_zero, mul_one, e2] at h2
        exact h2
      · rw [heU, max_eq_left h1, one_pow]; exact Real.one_le_rpow hN1 (by positivity)
    have heUa : eU ^ a ≤ N ^ (β / 8) := (pow_le_pow_right₀ heU1 (by omega)).trans heUm0
    have hVe : V ≤ Kv * eU := hV.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hKv)
    have hVa' : V ^ a ≤ Kv ^ a * N ^ (β / 8) := by
      calc V ^ a ≤ (Kv * eU) ^ a := pow_le_pow_left₀ hV0 hVe a
        _ = Kv ^ a * eU ^ a := mul_pow _ _ _
        _ ≤ Kv ^ a * N ^ (β / 8) := mul_le_mul_of_nonneg_left heUa (pow_nonneg hKv _)
    have hstep1 : N ^ (β / 8) * N ^ (β / 8) ≤ N ^ ((a : ℝ) * β / 2) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      nlinarith
    have htr := nodeTh_rows_ring_s_unq_4_aux_transfer NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hCrle a
        i hi1 (lam - 1 - i)
    rw [show i + (lam - 1 - i) = lam - 1 by omega] at htr
    have hϖ := nodeTh_rows_ring_s_unq_4_aux_varpi_lower NStar Cr Cg K hK χ₀ hχ η T hT lam hlam3
    have hNl0 : 0 ≤ T.pl.N (lam - 1) := hNnn _
    have hpow : T.pl.N (lam - 1) ^ ((a : ℝ) * (T.pl.P (lam - 1)).β / 2) ≤
        (T.pl.varpiS lam / c₀) ^ a := by
      have h1 : T.pl.N (lam - 1) ^ ((T.pl.P (lam - 1)).β / 2) ≤ T.pl.varpiS lam / c₀ := by
        rw [le_div_iff₀ hc₀pos, mul_comm]; exact hϖ
      calc T.pl.N (lam - 1) ^ ((a : ℝ) * (T.pl.P (lam - 1)).β / 2) =
            (T.pl.N (lam - 1) ^ ((T.pl.P (lam - 1)).β / 2)) ^ a := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNl0]; ring_nf
        _ ≤ (T.pl.varpiS lam / c₀) ^ a := pow_le_pow_left₀ (Real.rpow_nonneg hNl0 _) h1 a
    have hratio : Kv ^ a * (T.pl.varpiS lam / c₀) ^ a ≤ Cstr * T.pl.varpiS lam ^ a := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hc₀pos a)]
      have h1 : Kv ^ a ≤ r ^ a * c₀ ^ a := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ hKv
        calc Kv = Kv / c₀ * c₀ := by field_simp
          _ ≤ r * c₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc₀pos.le
      have h2 : r ^ a ≤ Cstr := by rw [hCstr]; exact pow_le_pow_right₀ hr1 haj
      have h3 : 0 ≤ T.pl.varpiS lam ^ a := pow_nonneg (hpos lam).2.1.le _
      calc Kv ^ a * T.pl.varpiS lam ^ a ≤
            (r ^ a * c₀ ^ a) * T.pl.varpiS lam ^ a := mul_le_mul_of_nonneg_right h1 h3
        _ ≤ (Cstr * c₀ ^ a) * T.pl.varpiS lam ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (pow_nonneg hc₀pos.le _)) h3
        _ = Cstr * T.pl.varpiS lam ^ a * c₀ ^ a := by ring
    calc V ^ a * T.pl.N i ^ ((T.pl.P i).β / 8) ≤ (Kv ^ a * N ^ (β / 8)) * N ^ (β / 8) :=
          mul_le_mul_of_nonneg_right hVa' (Real.rpow_nonneg hNpos.le _)
      _ = Kv ^ a * (N ^ (β / 8) * N ^ (β / 8)) := by ring
      _ ≤ Kv ^ a * N ^ ((a : ℝ) * β / 2) := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hKv _)
      _ ≤ Kv ^ a * T.pl.N (lam - 1) ^ ((a : ℝ) * (T.pl.P (lam - 1)).β / 2) :=
        mul_le_mul_of_nonneg_left htr (pow_nonneg hKv _)
      _ ≤ Kv ^ a * (T.pl.varpiS lam / c₀) ^ a := mul_le_mul_of_nonneg_left hpow (pow_nonneg hKv _)
      _ ≤ Cstr * T.pl.varpiS lam ^ a := hratio
      _ ≤ Cstr * T.pl.Ufan lam k a :=
        mul_le_mul_of_nonneg_left hU (pow_nonneg (zero_le_one.trans hr1) _)
      _ ≤ (Cstr + Cexc) * T.pl.Ufan lam k a := mul_le_mul_of_nonneg_right (by linarith) hU0

end SolutionConstruction
end Ring
end EulerBlowup
