/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanErrors.StructGauge
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates

public import EulerBlowup.SolutionConstruction.FanRing.FanBounds
import CAS.CEGA

/-!
# Base rows of the swirl error

The base rows of the site gradient error, first from the node velocity rows and then outright. From
time rows of the weighted node velocities, the swirl gradient error `siteG 0 - Theta 0 ξ 0` of the
base layer is smooth and bounded by the fan weights (`fanBridge_errG_base_rows_of_nodeVel`), and
the site rows of the tower supply the node velocity rows (`fanBridge_errG_base_rows`). The numerics
along the ring tower are checked by `cega` (`fanBridge_errG_base_rows_s_for_2_aux_numerics`).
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

/-- Arithmetic of the base swirl error rows for a layer: `(Kc Rnd)^j Kc σ_flat N^(-2+5β/2) P²` is at
most `D ψ₀ varpiS^j`. -/
private theorem fanBridge_errG_base_rows_s_for_2_aux_layer (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m, 1 ≤ m → ∀ j ≤ n + 1,
      (Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ j *
          (Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) ≤
        D * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ j) := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨C₁, hC₁⟩ := hFS.sigma_psi
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  set B : ℝ := max 1 C₁
  have hB1 : 1 ≤ B := le_max_left _ _
  set W : ℝ := max 1 ((T.pl.varpiS 0)⁻¹ ^ (n + 1))
  have hW1 : 1 ≤ W := le_max_left _ _
  set D : ℝ := Kc ^ (n + 2) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * (Real.sqrt κc * Cs) with hDdef
  have hD0 : 0 ≤ D := by rw [hDdef]; positivity
  refine ⟨D, hD0, fun m hm j hj ↦ ?_⟩
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  set N : ℝ := T.pl.N m with hNdef
  set β : ℝ := (T.pl.P m).β with hβdef
  have hβ : 0 < β := (T.pl.P m).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hψpos : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hϖpos : 0 < T.pl.varpiS m := (hFS.pos m).2
  have hϖmono : T.pl.varpiS 0 ≤ T.pl.varpiS m := by
    obtain ⟨q, _, hq1, hlad⟩ := hFS.varpi_ladder
    have hstep : ∀ i, T.pl.varpiS i ≤ T.pl.varpiS (i + 1) := fun i ↦
      (hlad i).trans (by nlinarith [(hFS.pos (i + 1)).2])
    have : ∀ i, T.pl.varpiS 0 ≤ T.pl.varpiS i := fun i ↦ by
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact ih.trans (hstep i)
    exact this m
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hψσϖ : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ B * T.pl.varpiS m := by
    calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m = T.pl.sigmaFlat m * T.pl.psi0 (m + 1) := mul_comm _ _
      _ ≤ C₁ * T.pl.varpiS m := (hC₁ m).1
      _ ≤ B * T.pl.varpiS m := mul_le_mul_of_nonneg_right (le_max_right _ _) hϖpos.le
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hσle : T.pl.sigmaFlat m ≤ Real.sqrt κc * Cs * T.pl.psi0 (m + 1) * N ^ (3 / 2 * β) := by
    have hs := hsize m hm
    have hX : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hNpos _
    have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hX.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hNpos, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ T.pl.psi0 (m + 1) := by nlinarith
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
      _ = Real.sqrt κc * Cs * T.pl.psi0 (m + 1) * N ^ (3 / 2 * β) := by ring
  have hun0 : 0 ≤ envU Cg T n m := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg hN1) _)) (pow_nonneg (by
      have :=
        (Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm).2.1; linarith) 3)
  have hψσ0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := mul_nonneg hψpos.le hσ0
  have hunj : envU Cg T n m ^ j ≤ U * N ^ (β / 8) := hU m hm j hj
  have hWj : (T.pl.varpiS 0)⁻¹ ^ j ≤ W := by
    rcases le_or_gt 1 ((T.pl.varpiS 0)⁻¹) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by omega)).trans (le_max_right _ _)
    · exact (pow_le_one₀ (by positivity) h1.le).trans hW1
  have hun_cur : envU Cg T n m ^ j ≤ U * W * N ^ (β / 8) * T.pl.varpiS m ^ j := by
    have hratio : 1 ≤ (T.pl.varpiS 0)⁻¹ ^ j * T.pl.varpiS m ^ j := by
      rw [← mul_pow]
      apply one_le_pow₀
      rw [inv_mul_eq_div]
      exact (one_le_div hϖ0).mpr hϖmono
    have hX8 : 0 ≤ U * N ^ (β / 8) := mul_nonneg (by linarith) (Real.rpow_nonneg hNpos.le _)
    calc envU Cg T n m ^ j ≤ U * N ^ (β / 8) * 1 := by rw [mul_one]; exact hunj
      _ ≤ U * N ^ (β / 8) * ((T.pl.varpiS 0)⁻¹ ^ j * T.pl.varpiS m ^ j) :=
        mul_le_mul_of_nonneg_left hratio hX8
      _ ≤ U * N ^ (β / 8) * (W * T.pl.varpiS m ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWj (pow_nonneg hϖpos.le _)) hX8
      _ = U * W * N ^ (β / 8) * T.pl.varpiS m ^ j := by ring
  have hψσj : (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j ≤ B ^ (n + 1) * T.pl.varpiS m ^ j := by
    calc (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j ≤
          (B * T.pl.varpiS m) ^ j := pow_le_pow_left₀ hψσ0 hψσϖ j
      _ = B ^ j * T.pl.varpiS m ^ j := mul_pow _ _ _
      _ ≤ B ^ (n + 1) * T.pl.varpiS m ^ j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hϖpos.le _)
  have hN8 : 1 ≤ N ^ (β / 8) := Real.one_le_rpow hN1 (by positivity)
  have hbr : (Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ j ≤
      Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS m ^ j := by
    have hK : Kc ^ j ≤ Kc ^ (n + 1) := pow_le_pow_right₀ hKc (by omega)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum : envU Cg T n m ^ j + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j ≤
        (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS m ^ j := by
      have hB' : B ^ (n + 1) * T.pl.varpiS m ^ j ≤
          B ^ (n + 1) * N ^ (β / 8) * T.pl.varpiS m ^ j := by
        have : B ^ (n + 1) * T.pl.varpiS m ^ j * 1 ≤
            B ^ (n + 1) * T.pl.varpiS m ^ j * N ^ (β / 8) :=
          mul_le_mul_of_nonneg_left hN8 (by positivity)
        linarith [this]
      calc envU Cg T n m ^ j + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j
          ≤ U * W * N ^ (β / 8) * T.pl.varpiS m ^ j + B ^ (n + 1) * N ^ (β / 8) * T.pl.varpiS m ^
            j := add_le_add hun_cur (hψσj.trans hB')
        _ = (U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS m ^ j := by ring
    have hs0 : 0 ≤ envU Cg T n m ^ j + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j :=
      add_nonneg (pow_nonneg hun0 _) (pow_nonneg hψσ0 _)
    calc (Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ j
        = Kc ^ j * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j := mul_pow _ _ _
      _ ≤ Kc ^ j * (2 ^ j * (envU Cg T n m ^ j + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ j)) :=
          mul_le_mul_of_nonneg_left (fan_err_rows_aux_add_pow _ _ hun0 hψσ0 j)
            (pow_nonneg (by linarith) _)
      _ ≤ Kc ^ (n + 1) * (2 ^ (n + 1) *
          ((U * W + B ^ (n + 1)) * N ^ (β / 8) * T.pl.varpiS m ^ j)) :=
          mul_le_mul hK (mul_le_mul h2 hsum hs0 (by positivity)) (by positivity) (by positivity)
      _ = Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) * N ^ (β / 8) *
          T.pl.varpiS m ^ j := by ring
  have hg0 : 0 ≤ T.gaugeL Cg m := by
    change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hN1)) _
  have hg2 : T.gaugeL Cg m ^ 2 ≤ N ^ (β / 2) := by
    have h : T.gaugeL Cg m ≤ N ^ (β / 4) := hP
    calc T.gaugeL Cg m ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hg0 h 2
      _ = N ^ (β / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
  have hg20 : 0 ≤ T.gaugeL Cg m ^ 2 := pow_nonneg hg0 2
  have hLv : Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) ≤
      Kc * (Real.sqrt κc * Cs * T.pl.psi0 (m + 1)) *
        (N ^ (3 / 2 * β) * N ^ (-2 + 5 / 2 * β) * N ^ (β / 2)) := by
    rw [← hNdef, ← hβdef]
    have h1 : T.pl.sigmaFlat m * N ^ (-2 + 5 / 2 * β) * T.gaugeL Cg m ^ 2 ≤
        (Real.sqrt κc * Cs * T.pl.psi0 (m + 1) * N ^ (3 / 2 * β)) * N ^ (-2 + 5 / 2 * β) *
          N ^ (β / 2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hσle (Real.rpow_nonneg hNpos.le _)) hg2 hg20
          (by positivity)
    calc Kc * (T.pl.sigmaFlat m * N ^ (-2 + 5 / 2 * β) * T.gaugeL Cg m ^ 2)
        ≤ Kc * ((Real.sqrt κc * Cs * T.pl.psi0 (m + 1) * N ^ (3 / 2 * β)) * N ^
          (-2 + 5 / 2 * β) * N ^ (β / 2)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Kc * (Real.sqrt κc * Cs * T.pl.psi0 (m + 1)) *
          (N ^ (3 / 2 * β) * N ^ (-2 + 5 / 2 * β) * N ^ (β / 2)) := by ring
  have hNpow : N ^ (β / 8) * (N ^ (3 / 2 * β) * N ^ (-2 + 5 / 2 * β) * N ^ (β / 2)) ≤ 1 := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    linarith
  have hcur0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ j :=
    mul_nonneg hψpos.le (pow_nonneg hϖpos.le _)
  set A : ℝ := Kc ^ (n + 1) * 2 ^ (n + 1) * (U * W + B ^ (n + 1)) with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hLvG0 :
      0 ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) :=
    mul_nonneg (by linarith) (mul_nonneg
      (mul_nonneg hσ0 (Real.rpow_nonneg (by rw [← hNdef]; exact hNpos.le) _)) hg20)
  calc (Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ j * (Kc *
      (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 5 / 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2))
      ≤ (A * N ^ (β / 8) * T.pl.varpiS m ^ j) *
        (Kc * (Real.sqrt κc * Cs * T.pl.psi0 (m + 1)) *
          (N ^ (3 / 2 * β) * N ^ (-2 + 5 / 2 * β) * N ^ (β / 2))) :=
        mul_le_mul hbr hLv hLvG0 (by positivity)
    _ = (A * (Kc * (Real.sqrt κc * Cs))) * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ j) *
          (N ^ (β / 8) * (N ^ (3 / 2 * β) * N ^ (-2 + 5 / 2 * β) * N ^ (β / 2))) := by ring
    _ ≤ (A * (Kc * (Real.sqrt κc * Cs))) * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ j) * 1 :=
        mul_le_mul_of_nonneg_left hNpow (mul_nonneg (mul_nonneg hA0 (by positivity)) hcur0)
    _ = D * (T.pl.psi0 (m + 1) * T.pl.varpiS m ^ j) := by rw [hDdef, hAdef]; ring

/-- The same arithmetic for the child layer. -/
private theorem fanBridge_errG_base_rows_s_for_2_aux_child (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc) :
    ∃ Dc : ℝ, 0 ≤ Dc ∧ ∀ m, 1 ≤ m → ∀ j ≤ n + 1, ∀ (Ls' Lv' : ℝ), 0 ≤ Ls' →
      Ls' ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)) →
      0 ≤ Lv' → Lv' ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2) →
      Ls' ^ (j + 1) * Lv' ≤ Dc := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hκ := hT.kpos
  obtain ⟨U, hU1, hU⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨Cs, hCs1, hsize⟩ := Snd_scale4_ring_aux_size NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨l₀, hl₀⟩ := hFS.exceptional n
  obtain ⟨V, hV⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun m j ↦
      (Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β))) ^ (j + 1) *
        (Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ x : ℝ, x = max 1 (Real.sqrt κc * Cs) := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := hS ▸ le_max_left _ _
  obtain ⟨Dtail, hDtail⟩ : ∃ x : ℝ, x = Kc ^ (n + 3) * (2 ^ (n + 2) * (U * U + S ^ (n + 2))) :=
    ⟨_, rfl⟩
  have hDtail0 : 0 ≤ Dtail := by rw [hDtail]; positivity
  obtain ⟨Dc, hDc⟩ : ∃ x : ℝ, x = Dtail + ∑ m ∈ Finset.range l₀, ∑ j ∈ Finset.range (n + 2),
      |V m j| := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range l₀, ∑ j ∈ Finset.range (n + 2), |V m j| :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨Dc, by rw [hDc]; positivity, fun m hm j hj Ls' Lv' hLs0 hLsle hLv0 hLvle ↦ ?_⟩
  obtain ⟨hNe, hNp1, _, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  obtain ⟨N, hNdef⟩ : ∃ x : ℝ, x = T.pl.N m := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = (T.pl.P m).β := ⟨_, rfl⟩
  have hβ : 0 < β := hβdef ▸ (T.pl.P m).β_pos
  have hβle : β ≤ 1 / 80 := hβdef ▸ (T.pl.P m).β_le
  have hN1 : 1 ≤ N := hNdef ▸ le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hg0 : 0 ≤ T.gaugeL Cg m := by
    change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
    unfold LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm, ← hNdef]; exact hN1)) _
  have hVle : Ls' ^ (j + 1) * Lv' ≤ V m j := by
    rw [hV]; exact mul_le_mul (pow_le_pow_left₀ hLs0 hLsle _) hLvle hLv0
        (pow_nonneg (hLs0.trans hLsle) _)
  refine hVle.trans ?_
  by_cases hml : l₀ ≤ m
  swap
  · push Not at hml
    have h1 : |V m j| ≤ ∑ j' ∈ Finset.range (n + 2), |V m j'| :=
      Finset.single_le_sum (f := fun j' ↦ |V m j'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ j' ∈ Finset.range (n + 2), |V m j'| ≤ ∑ m' ∈ Finset.range l₀,
        ∑ j' ∈ Finset.range (n + 2), |V m' j'| :=
      Finset.single_le_sum (f := fun m' ↦ ∑ j' ∈ Finset.range (n + 2), |V m' j'|) (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hml)
    rw [hDc]; linarith [le_abs_self (V m j)]
  have hnm : n ≤ Tower.m0β (T.pl.P m).β := hl₀ m hml
  have hjβ : ((j : ℝ) + 1) * β ≤ 1 / 8 := by
    have hfl : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
    have hm0 : ((Tower.m0β (T.pl.P m).β : ℕ) : ℝ) ≤ 1 / (8 * β) - 2 := by
      unfold Tower.m0β; rw [← hβdef]
      have h10 : (10 : ℝ) ≤ ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) := by
        have : (10 : ℕ) ≤ Nat.floor (1 / (8 * β)) :=
          Nat.le_floor (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
        exact_mod_cast this
      rw [Nat.cast_sub (by exact_mod_cast (show (10 : ℝ) ≤ _ from h10))]
      push_cast; linarith
    have hj' : (j : ℝ) + 1 ≤ 1 / (8 * β) := by
      have : (j : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
      have : (n : ℝ) ≤ Tower.m0β (T.pl.P m).β := by exact_mod_cast hnm
      linarith
    calc ((j : ℝ) + 1) * β ≤ (1 / (8 * β)) * β := mul_le_mul_of_nonneg_right hj' hβ.le
      _ = 1 / 8 := by field_simp
  have hψpos : 0 < T.pl.psi0 (m + 1) := (hFS.pos m).1
  have hψle1 : T.pl.psi0 (m + 1) ≤ 1 := by
    have h := (Tower.schedule_sizes_ring _ T Cg (m + 1) (hT.state (m + 1) (by omega))).1 (m + 1)
        (by omega) le_rfl
    linarith [h.2.1]
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hσle : T.pl.sigmaFlat m ≤ S * N ^ (3 / 2 * β) := by
    have hs := hsize m hm
    rw [← hNdef, ← hβdef] at hs
    have hX : 0 < N ^ (3 / 2 * β) := Real.rpow_pos_of_pos hNpos _
    have hsqA : Real.sqrt (T.pl.Aflat m) ≤ Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β) := by
      have h1 := mul_le_mul_of_nonneg_right hs hX.le
      rw [mul_comm (N ^ (-(3 / 2 * β))) _, mul_assoc, ← Real.rpow_add hNpos, show -(3 / 2 * β) +
          3 / 2 * β = 0 by ring,
        Real.rpow_zero, mul_one] at h1
      exact h1
    have hψ2 : T.pl.psi0 (m + 1) ^ 2 ≤ 1 := pow_le_one₀ hψpos.le hψle1
    unfold TowerData.sigmaFlat
    rw [Real.sqrt_mul hκ.le]
    calc Real.sqrt κc * Real.sqrt (T.pl.Aflat m) ≤
          Real.sqrt κc * (Cs * T.pl.psi0 (m + 1) ^ 2 * N ^ (3 / 2 * β)) :=
          mul_le_mul_of_nonneg_left hsqA (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt κc * (Cs * 1 * N ^ (3 / 2 * β)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ2 (by linarith)) hX.le
      _ = (Real.sqrt κc * Cs) * N ^ (3 / 2 * β) := by ring
      _ ≤ S * N ^ (3 / 2 * β) := mul_le_mul_of_nonneg_right (hS ▸ le_max_right _ _) hX.le
  have hun0 : 0 ≤ envU Cg T n m := by
    unfold envU
    have hK0 : 0 ≤ Layer.Kreg n (T.pl.P m).β := by unfold Layer.Kreg; positivity
    exact mul_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Real.log_nonneg (hNdef ▸ hN1)) _))
        (pow_nonneg (by linarith) 3)
  have hψσ0 : 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := mul_nonneg hψpos.le hσ0
  have hunj : envU Cg T n m ^ (j + 1) ≤ U * U * N ^ (β / 4) := by
    have h1 := hU m hm j hj
    have h2 := hU m hm 1 (by omega)
    rw [pow_one, ← hNdef, ← hβdef] at h2; rw [← hNdef, ← hβdef] at h1
    calc envU Cg T n m ^ (j + 1) = envU Cg T n m ^ j * envU Cg T n m := pow_succ _ _
      _ ≤ (U * N ^ (β / 8)) * (U * N ^ (β / 8)) := mul_le_mul h1 h2 hun0 (by positivity)
      _ = U * U * (N ^ (β / 8) * N ^ (β / 8)) := by ring
      _ = U * U * N ^ (β / 4) := by rw [← Real.rpow_add hNpos]; ring_nf
  have hψσj : (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1) ≤
      S ^ (n + 2) * N ^ (3 / 16 : ℝ) := by
    have h1 : T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤ S * N ^ (3 / 2 * β) := by
      calc T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ≤
            1 * T.pl.sigmaFlat m := mul_le_mul_of_nonneg_right hψle1 hσ0
        _ = T.pl.sigmaFlat m := one_mul _
        _ ≤ S * N ^ (3 / 2 * β) := hσle
    calc (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1) ≤
          (S * N ^ (3 / 2 * β)) ^ (j + 1) := pow_le_pow_left₀ hψσ0 h1 _
      _ = S ^ (j + 1) * N ^ (3 / 2 * β * (j + 1)) := by
          rw [mul_pow, ← Real.rpow_natCast (N ^ (3 / 2 * β)), ← Real.rpow_mul hNpos.le];
              push_cast; ring_nf
      _ ≤ S ^ (n + 2) * N ^ (3 / 16 : ℝ) := by
          refine mul_le_mul (pow_le_pow_right₀ hS1 (by omega))
              (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (Real.rpow_nonneg hNpos.le _)
            (by positivity)
          have h : 3 / 2 * β * ((j : ℝ) + 1) = 3 / 2 * (((j : ℝ) + 1) * β) := by ring
          rw [h]; linarith only [hjβ]
  have hbr : ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β)) ^ (j + 1) ≤
      2 ^ (n + 2) * (U * U + S ^ (n + 2)) * N ^ ((3 / 16 : ℝ) + β / 4) * N ^ (3 / 32 : ℝ) := by
    rw [mul_pow]
    have hsum : (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1) ≤
        2 ^ (n + 2) * (U * U + S ^ (n + 2)) * N ^ ((3 / 16 : ℝ) + β / 4) := by
      have hadd := fan_err_rows_aux_add_pow _ _ hun0 hψσ0 (j + 1)
      have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hNab : N ^ (β / 4) ≤ N ^ ((3 / 16 : ℝ) + β / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hNbb : N ^ (3 / 16 : ℝ) ≤ N ^ ((3 / 16 : ℝ) + β / 4) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hin : envU Cg T n m ^ (j + 1) + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1) ≤
          (U * U + S ^ (n + 2)) * N ^ ((3 / 16 : ℝ) + β / 4) := by
        calc envU Cg T n m ^ (j + 1) + (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1)
            ≤ U * U * N ^ ((3 / 16 : ℝ) + β / 4) + S ^ (n + 2) * N ^ ((3 / 16 : ℝ) + β / 4) :=
              add_le_add (hunj.trans (mul_le_mul_of_nonneg_left hNab (by positivity)))
                (hψσj.trans (mul_le_mul_of_nonneg_left hNbb (by positivity)))
          _ = (U * U + S ^ (n + 2)) * N ^ ((3 / 16 : ℝ) + β / 4) := by ring
      calc (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1)
          ≤ 2 ^ (j + 1) * (envU Cg T n m ^ (j + 1) +
            (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ^ (j + 1)) := hadd
        _ ≤ 2 ^ (n + 2) * ((U * U + S ^ (n + 2)) * N ^ ((3 / 16 : ℝ) + β / 4)) :=
            mul_le_mul h2 hin (add_nonneg (pow_nonneg hun0 _) (pow_nonneg hψσ0 _)) (by positivity)
        _ = _ := by ring
    have hpw : (N ^ (3 / 4 * β)) ^ (j + 1) ≤ N ^ (3 / 32 : ℝ) := by
      rw [← Real.rpow_natCast (N ^ (3 / 4 * β)), ← Real.rpow_mul hNpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      push_cast
      have h : 3 / 4 * β * ((j : ℝ) + 1) = 3 / 4 * (((j : ℝ) + 1) * β) := by ring
      rw [h]; linarith only [hjβ]
    exact mul_le_mul hsum hpw (pow_nonneg (Real.rpow_nonneg hNpos.le _) _) (by positivity)
  have hg2 : T.gaugeL Cg m ^ 2 ≤ N ^ (β / 2) := by
    have h : T.gaugeL Cg m ≤ N ^ (β / 4) := by rw [hNdef, hβdef]; exact hP
    calc T.gaugeL Cg m ^ 2 ≤ (N ^ (β / 4)) ^ 2 := pow_le_pow_left₀ hg0 h 2
      _ = N ^ (β / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
  have hvel : T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2 ≤
      N ^ (-2 + 2 * β) * N ^ (β / 2) := by
    rw [← hNdef, ← hβdef]; exact mul_le_mul_of_nonneg_left hg2 (Real.rpow_nonneg hNpos.le _)
  have hNpow : N ^ ((3 / 16 : ℝ) + β / 4) * N ^ (3 / 32 : ℝ) *
      (N ^ (-2 + 2 * β) * N ^ (β / 2)) ≤ 1 := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    linarith
  have hKj : Kc ^ (j + 1) ≤ Kc ^ (n + 2) := pow_le_pow_right₀ hKc (by omega)
  rw [hV]
  change (Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
      (3 / 4 * (T.pl.P m).β))) ^ (j + 1) *
      (Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) ≤ Dc
  rw [mul_pow, ← hNdef, ← hβdef]
  rw [← hNdef, ← hβdef] at hvel
  calc Kc ^ (j + 1) * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * N ^ (3 / 4 * β)) ^
        (j + 1) *
        (Kc * (N ^ (-2 + 2 * β) * T.gaugeL Cg m ^ 2))
      ≤ Kc ^ (n + 2) * (2 ^ (n + 2) * (U * U + S ^ (n + 2)) * N ^
        ((3 / 16 : ℝ) + β / 4) * N ^ (3 / 32 : ℝ)) *
        (Kc * (N ^ (-2 + 2 * β) * N ^ (β / 2))) := by
        refine mul_le_mul (mul_le_mul hKj hbr (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hvel (by linarith)) ?_ (by positivity)
        exact mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg hNpos.le _) (pow_nonneg hg0 2))
    _ = Kc ^ (n + 3) * (2 ^ (n + 2) * (U * U + S ^ (n + 2))) *
        (N ^ ((3 / 16 : ℝ) + β / 4) * N ^ (3 / 32 : ℝ) * (N ^ (-2 + 2 * β) * N ^ (β / 2))) := by
      ring
    _ ≤ Kc ^ (n + 3) * (2 ^ (n + 2) * (U * U + S ^ (n + 2))) * 1 :=
      mul_le_mul_of_nonneg_left hNpow (by positivity)
    _ = Dtail := by rw [hDtail]; ring
    _ ≤ Dc := by rw [hDc]; linarith

/-- Comparison of the summed base rows with the fan weight: `N₀ ∑ Ls^j Lv ≤ C ψ₀(1) Ufan 0 k j`. -/
theorem fanBridge_errG_base_rows_s_for_2_aux_cmp (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) (n : ℕ) (Kc : ℝ) (hKc : 1 ≤ Kc)
    (Ls Lv Ls' Lv' : ℕ → ℝ)
    (hLs : ∀ m, 1 ≤ m → 0 ≤ Ls m ∧
      Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m))
    (hLv : ∀ m, 1 ≤ m → 0 ≤ Lv m ∧
      Lv m ≤ Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m))
    (hLs' : ∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
      Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
        (3 / 4 * (T.pl.P m).β)))
    (hLv' : ∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
      Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ j ≤ n + 1,
      T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 k, Ls l ^ j * Lv l + Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
        C * T.pl.psi0 1 * T.pl.Ufan 0 k j := by
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨D, hD0, hlayer⟩ :=
    fanBridge_errG_base_rows_s_for_2_aux_layer NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc hKc
  obtain ⟨Dc, hDc0, hchildB⟩ :=
    fanBridge_errG_base_rows_s_for_2_aux_child NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc hKc
  have hxi := hFS.xi_sum
  choose Ξ _ using hxi
  set Ξs : ℝ := ∑ j ∈ Finset.range (n + 2), Ξ j
  have hψ1 : 0 < T.pl.psi0 1 := (hFS.pos 0).1
  have hϖ0 : 0 < T.pl.varpiS 0 := (hFS.pos 0).2
  set W : ℝ := max 1 ((T.pl.varpiS 0)⁻¹ ^ (n + 1))
  have hW1 : 1 ≤ W := le_max_left _ _
  have hN00 : 0 ≤ T.pl.base.N0 := T.pl.base.N0_pos.le
  set C : ℝ := T.pl.base.N0 * (D + Dc * (T.pl.psi0 1)⁻¹ * W) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; have := hψ1.le; positivity
  refine ⟨C, hC0, fun k hk j hj ↦ ?_⟩
  have hpin : ∀ l, 1 ≤ l → T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) *
      T.gaugeL Cg l ≤
      T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 5 / 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2 := by
    intro l hl
    obtain ⟨hNe, hNprev1, hNprevle, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNl : T.pl.N l = (T.pl.P l).N := by simp [TowerData.N, show l ≠ 0 by omega]
    have hg1 : 1 ≤ T.gaugeL Cg l := by
      change 1 ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β)
      unfold LayerParams.gauge
      rw [← hNl]; exact hNprev1.trans hNprevle
    have hg0 : 0 ≤ T.gaugeL Cg l := zero_le_one.trans hg1
    have hσ0 : 0 ≤ T.pl.sigmaFlat l := by unfold TowerData.sigmaFlat; exact Real.sqrt_nonneg _
    have hNpow : T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) ≤ T.pl.N l ^ (-2 + 5 / 2 * (T.pl.P l).β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by have := (T.pl.P l).β_pos; linarith)
    have hg2 : T.gaugeL Cg l ≤ T.gaugeL Cg l ^ 2 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hNpow hσ0) hg2 hg0
        (mul_nonneg hσ0 (Real.rpow_nonneg (by linarith) _))
  have hterm : ∀ l, 1 ≤ l → Ls l ^ j * Lv l ≤ D * (T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j) := by
    intro l hl
    obtain ⟨hLs0, hLsle⟩ := hLs l hl
    obtain ⟨hLv0, hLvle⟩ := hLv l hl
    have hVle := hLvle.trans (mul_le_mul_of_nonneg_left (hpin l hl) (by linarith))
    calc Ls l ^ j * Lv l ≤ (Kc * (envU Cg T n l + T.pl.psi0 (l + 1) * T.pl.sigmaFlat l)) ^ j *
          (Kc * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 5 / 2 * (T.pl.P l).β) * T.gaugeL Cg l ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ hLs0 hLsle j) hVle hLv0 (pow_nonneg (hLs0.trans hLsle) _)
      _ ≤ D * (T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j) := hlayer l hl j hj
  have hU : T.pl.psi0 1 * T.pl.Ufan 0 k j = ∑ l ∈ Finset.Icc 0 k,
      T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j := by
    unfold TowerData.Ufan
    rw [show (0 : ℕ) + 1 = 1 from rfl, mul_div_cancel₀ _ hψ1.ne']
  have hcur0 : ∀ l, 0 ≤ T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j := fun l ↦
    mul_nonneg (hFS.pos l).1.le (pow_nonneg (hFS.pos l).2.le _)
  have hsum1 : ∑ l ∈ Finset.Icc 1 k, Ls l ^ j * Lv l ≤ D * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by
    calc ∑ l ∈ Finset.Icc 1 k, Ls l ^ j * Lv l ≤ ∑ l ∈ Finset.Icc 1 k,
          D * (T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j) :=
          Finset.sum_le_sum fun l hl ↦ hterm l (Finset.mem_Icc.mp hl).1
      _ = D * ∑ l ∈ Finset.Icc 1 k, T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j := by rw [Finset.mul_sum]
      _ ≤ D * ∑ l ∈ Finset.Icc 0 k, T.pl.psi0 (l + 1) * T.pl.varpiS l ^ j := by
          apply mul_le_mul_of_nonneg_left _ hD0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
              fun l _ _ ↦ hcur0 l
      _ = D * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by rw [hU]
  have hchild : Ls' (k + 1) ^ (j + 1) * Lv' (k + 1) ≤ Dc :=
    hchildB (k + 1) (by omega) j hj (Ls' (k + 1)) (Lv' (k + 1)) (hLs' (k + 1) (by omega)).1
      (hLs' (k + 1) (by omega)).2
      (hLv' (k + 1) (by omega)).1 (hLv' (k + 1) (by omega)).2
  have hown : T.pl.varpiS 0 ^ j ≤ T.pl.Ufan 0 k j := hFS.U_own 0 k j (Nat.zero_le _)
  have hWj : (T.pl.varpiS 0 ^ j)⁻¹ ≤ W := by
    rw [← inv_pow]
    rcases le_or_gt 1 ((T.pl.varpiS 0)⁻¹) with h1 | h1
    · exact (pow_le_pow_right₀ h1 (by omega)).trans (le_max_right _ _)
    · exact (pow_le_one₀ (by positivity) h1.le).trans hW1
  have hUpos : 0 < T.pl.Ufan 0 k j := hFS.U_pos 0 k j (Nat.zero_le _)
  have hDU : Dc ≤ Dc * (T.pl.psi0 1)⁻¹ * W * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by
    have hϖj : 0 < T.pl.varpiS 0 ^ j := pow_pos hϖ0 _
    have h1 : 1 ≤ (T.pl.varpiS 0 ^ j)⁻¹ * T.pl.Ufan 0 k j := by
      rw [inv_mul_eq_div]; exact (one_le_div hϖj).mpr hown
    have h2 : (T.pl.varpiS 0 ^ j)⁻¹ * T.pl.Ufan 0 k j ≤ W * T.pl.Ufan 0 k j :=
      mul_le_mul_of_nonneg_right hWj hUpos.le
    calc Dc ≤ Dc * 1 := by rw [mul_one]
      _ ≤ Dc * (W * T.pl.Ufan 0 k j) := mul_le_mul_of_nonneg_left (h1.trans h2) hDc0
      _ = Dc * (T.pl.psi0 1)⁻¹ * W * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by field_simp
  rw [mul_add]
  have hA : T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 k, Ls l ^ j * Lv l ≤
      T.pl.base.N0 * D * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by
    nlinarith
  have hB : T.pl.base.N0 * (Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
      T.pl.base.N0 * (Dc * (T.pl.psi0 1)⁻¹ * W) * (T.pl.psi0 1 * T.pl.Ufan 0 k j) := by nlinarith
  calc T.pl.base.N0 * ∑ l ∈ Finset.Icc 1 k, Ls l ^ j * Lv l + T.pl.base.N0 * (Ls' (k + 1) ^
      (j + 1) * Lv' (k + 1))
      ≤ T.pl.base.N0 * D * (T.pl.psi0 1 * T.pl.Ufan 0 k j) +
        T.pl.base.N0 * (Dc * (T.pl.psi0 1)⁻¹ * W) * (T.pl.psi0 1 * T.pl.Ufan 0 k j) :=
          add_le_add hA hB
    _ = C * T.pl.psi0 1 * T.pl.Ufan 0 k j := by rw [hCdef]; ring

/-- `316 ≤ sqrt (10^5)`, checked by `cega`. -/
theorem fanBridge_errG_base_rows_s_for_2_aux_num2 : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega

/-- `N₀ N₁^(-2+2β) P ≤ 1` and `varpiS 0 ≥ 1` along the ring tower. -/
theorem fanBridge_errG_base_rows_s_for_2_aux_numerics (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) ≤ 1 ∧ 1 ≤ T.pl.varpiS 0 := by
  have hB := hT.base
  obtain ⟨hNe, -, -, hP, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle 1 le_rfl
  set N : ℝ := T.pl.N 1
  set β : ℝ := (T.pl.P 1).β
  have hβ : 0 < β := (T.pl.P 1).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P 1).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  constructor
  · have hN0 : T.pl.base.N0 ≤ Real.log N := hT.basesmall.1
    have hlog : Real.log N ≤ N := by
      have h := Real.log_le_sub_one_of_pos hNpos
      linarith
    have hP' : T.gaugeL Cg 1 ≤ N ^ (β / 4) := hP
    have hX : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) = N ^ (-2 + 2 * β) := rfl
    rw [hX]
    have hg0 : 0 ≤ T.gaugeL Cg 1 := by
      unfold TowerData.gaugeL LayerParams.gauge
      have hNm : T.pl.N 1 = (T.pl.P 1).N := by simp [TowerData.N]
      exact Real.rpow_nonneg (Real.log_nonneg (by rw [← hNm]; exact hN1)) _
    calc T.pl.base.N0 * (N ^ (-2 + 2 * β) * T.gaugeL Cg 1)
        ≤ N * (N ^ (-2 + 2 * β) * N ^ (β / 4)) :=
          mul_le_mul (hN0.trans hlog) (mul_le_mul_of_nonneg_left hP' (Real.rpow_nonneg hNpos.le _))
            (mul_nonneg (Real.rpow_nonneg hNpos.le _) hg0) hNpos.le
      _ = N ^ (1 : ℝ) * N ^ ((-2 + 2 * β) + β / 4) := by rw [Real.rpow_one, ← Real.rpow_add hNpos]
      _ = N ^ (1 + ((-2 + 2 * β) + β / 4)) := by rw [← Real.rpow_add hNpos]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  · have hA : T.pl.Agrad 0 (T.pl.manStart 1) =
        T.pl.base.A0 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl _).2.2.1
    have hψ : T.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      unfold TowerData.psi0 LayerParams.psi0
      rw [hB.steer1, hB.units1, hB.normalisation]
    unfold TowerData.varpiS
    rw [hA, hB.normalisation, hψ]
    have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
    have hs2pos : 0 < Real.sqrt 2 := by positivity
    have h3 : (1 / 46.42 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
    have h5 := fanBridge_errG_base_rows_s_for_2_aux_num2
    have hq : 0.45 / (1.415 : ℝ) ≤ 0.45 / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by norm_num) hs2pos hs2
    calc (1 : ℝ) ≤ (0.45 / 1.415) * (1 / 46.42) * 316 := by norm_num
      _ ≤ 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 1e5 :=
          mul_le_mul (mul_le_mul hq h3 (by norm_num) (by positivity)) h5 (by norm_num)
            (by positivity)

/-- Core of `fanBridge_errG_base_rows_of_nodeVel`: the base swirl gradient error rows from the node
velocity rows and the base tilt rows. -/
private theorem fanBridge_errG_base_rows_of_nodeVel_aux_main (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (thr4 : ℝ → ℝ) (Kc4 : Tower.ThrConsts) (hKc4 : Kc4.r₀ = g.r₀ ∧ Kc4.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc4 β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (n a a₁ : ℕ) (ha₁ : a₁ ≤ n + 1)
    (hNV : ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C))
        (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (htilt0 : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i)
    (hcmp : ∀ (Kc : ℝ), 1 ≤ Kc → ∀ (Ls Lv Ls' Lv' : ℕ → ℝ),
      (∀ m, 1 ≤ m → 0 ≤ Ls m ∧ Ls m ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) →
      (∀ m, 1 ≤ m → 0 ≤ Lv m ∧ Lv m ≤
          Kc * (T.pl.sigmaFlat m * T.pl.N m ^ (-2 + 7 / 4 * (T.pl.P m).β) * T.gaugeL Cg m)) →
      (∀ m, 1 ≤ m → 0 ≤ Ls' m ∧
          Ls' m ≤ Kc * ((envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) * T.pl.N m ^
            (3 / 4 * (T.pl.P m).β))) →
      (∀ m, 1 ≤ m → 0 ≤ Lv' m ∧
          Lv' m ≤ Kc * (T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ^ 2)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ j ≤ n + 1,
        T.pl.base.N0 * (∑ l ∈ Finset.Icc 1 k,
          Ls l ^ j * Lv l + Ls' (k + 1) ^ (j + 1) * Lv' (k + 1)) ≤
          C * T.pl.psi0 1 * T.pl.Ufan 0 k j)
    (hD : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ b.ell0 / 4)
    (hN0D : T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) ≤ 1)
    (hϖ0 : 1 ≤ T.pl.varpiS 0) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
          (Icc 0 (T.pl.t (k + 1)))) ∧
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i := by
  have hB := hT.base
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨_, _, hpos, -, -, ⟨CU, hU⟩, hcur_eq, -, hshift, -, -, -⟩ :=
    SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have htpos : ∀ k, 1 ≤ k → 0 < T.pl.t k := fun k hk ↦ by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [ht0] at this
  have hψ1 : 0 < T.pl.psi0 1 := (hpos 0).1
  have hψ1le : T.pl.psi0 1 ≤ 1 :=
    (fanBridge_psi0_le_one NStar Cr Cg K hK χ₀ hχ η T hT 0).trans (by norm_num)
  have hN0 : 0 < T.pl.base.N0 := by
    have h1 := hB.N0_ge; rw [hB.normalisation] at h1
    have : (0 : ℝ) < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hψC : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := fun k hk ↦ by
    obtain ⟨hD', hrun⟩ := hT.run k hk; exact hrun.smooth
  have hvel : ∀ k, ContDiffOn ℝ ∞ T.xcDot (Icc 0 (T.pl.t (k + 1))) := fun k ↦ by
    have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
    have hU₂ : UniqueDiffOn ℝ (Icc 0 (T.pl.t (k + 2))) :=
      uniqueDiffOn_Icc ((htpos (k + 1) (by omega)).trans h12)
    have hdx := ((contDiffOn_infty_iff_derivWithin hU₂).1 (hxc (k + 1))).2
    refine (hdx.mono (Icc_subset_Icc le_rfl h12.le)).congr fun s hs ↦ ?_
    change derivWithin T.xc (Ici 0) s = _
    apply derivWithin_congr_set
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hs.2 h12)] with u hu
    apply propext
    exact ⟨fun h ↦ ⟨h, (mem_Iio.1 hu).le⟩, fun h ↦ h.1⟩
  have hdTot : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), T.dTot 0 s ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 := by
    intro k s hs
    have hk1 : T.pl.t (k + 1) ∈ T.pl.I (k + 1) :=
      ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    refine le_trans ?_ (hT.dtot (k + 1) _ hk1)
    change (∫ u in (0 : ℝ)..s, ‖T.xcDot u‖) ≤ ∫ u in (0 : ℝ)..T.pl.t (k + 1), ‖T.xcDot u‖
    have hc := (hvel k).continuousOn.norm
    have h1 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume 0 s :=
      (hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable (fun u ↦ ‖T.xcDot u‖) volume s (T.pl.t (k + 1)) :=
      (hc.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have : 0 ≤ ∫ u in s..T.pl.t (k + 1), ‖T.xcDot u‖ :=
      intervalIntegral.integral_nonneg hs.2 fun u _ ↦ norm_nonneg _
    linarith
  have hcore : ∀ k, ∀ s ∈ Icc 0 (T.pl.t (k + 1)), ‖T.xc s‖ < b.ell0 / 2 := by
    intro k s hs
    have h1 := (Tower.site_within_dTot T s hs.1 hB.xc_zero
      (((hxc k).mono (Icc_subset_Icc le_rfl hs.2)).of_le (by norm_num))).1
    have hℓ := b.ell0_pos
    linarith [hdTot k s hs]
  have hc0 : ∀ k, 1 ≤ k → ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.base.N0 * T.basePhaseOff s| ≤ 1 := by
    intro k hk s hs
    have hξC : ContinuousOn (fun u ↦ T.pl.xiN 0 u) (Icc 0 (T.pl.t (k + 1))) := by
      have : (fun u ↦ T.pl.xiN 0 u) = fun u ↦ frameE2 (T.pl.ψ u) := by
        funext u; simp [Tower.TowerData.xiN]
      rw [this]; unfold frameE2
      have hψc := (hψC k hk).continuousOn
      exact ((Real.continuous_sin.comp_continuousOn hψc).neg.smul continuousOn_const).add
        ((Real.continuous_cos.comp_continuousOn hψc).smul continuousOn_const)
    have hg : ContinuousOn (fun u ↦ inner ℝ (T.pl.xiN 0 u) (T.xcDot u)) (Icc 0 (T.pl.t (k + 1))) :=
      hξC.inner (hvel k).continuousOn
    have hcb := fanBridge_errG_base_rows_s_cyl_8_aux_cbound T hg (hvel k).continuousOn s hs
    rw [abs_mul, abs_of_pos hN0]
    calc T.pl.base.N0 * |T.basePhaseOff s| ≤
          T.pl.base.N0 * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) :=
          mul_le_mul_of_nonneg_left (hcb.trans (hdTot k s hs)) hN0.le
      _ ≤ 1 := hN0D
  have hEsm : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦
      Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Icc 0 (T.pl.t (k + 1))) :=
    fun k hk ↦ (fanBridge_errG_base_rows_s_cyl_8_aux_Esmooth T hB (htpos (k + 1) (by omega))
      (hSF.t_strictMono (by omega : k + 1 < k + 2)) (hψC k hk) (hxc (k + 1)) (hcore k)).2.2
  refine ⟨hEsm, ?_⟩
  obtain ⟨Ccmp, hCcmp0, hlay⟩ := xcDot_layer_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT n a₁ ha₁ hNV
    (fun l hl k₂ hk₂ hlk ↦
      (fanBridge_layer_cut NStar Cr Cg thr4 Kc4 hKc4 hNring hCg K hK χ₀ hχ η hNcutR
      T hT hΘ l hl k₂ hk₂ hlk).2.2) hcmp hϖ0
  obtain ⟨Ct, hCt⟩ := htilt0
  set Pτ : ℝ := |Ct|
  set cτ : ℝ := (Pτ + 1) * (2 ^ a₁ * CU * (Pτ ^ 2 + 1) + 1) ^ a₁
  set P : ℝ := 1 + (2 ^ a₁ * CU * (Pτ * cτ) + 2 ^ a₁ * CU * cτ) * ((a₁ + 1) * Ccmp)
  set Ccc : ℝ := (P + 1) * (2 ^ a₁ * CU * (P ^ 2 + 1) + 1) ^ a₁
  refine ⟨(2 ^ a₁ * CU * (Ccc + 1) * (Pτ * cτ + cτ)) / T.pl.psi0 1 ^ 2, ?_⟩
  intro i hi k hk t' ht' _
  have hk1 : T.pl.t k < T.pl.t (k + 1) := hSF.t_strictMono (Nat.lt_succ_self k)
  have h12 : T.pl.t (k + 1) < T.pl.t (k + 2) := hSF.t_strictMono (by omega)
  have hT1T : T.pl.t (k + 1) < T.pl.Tstar := hSF.t_lt (k + 1)
  have hW : Kit.Weight.SubMult CU (fun i ↦ T.pl.Ufan 0 k i) := hU 0 k (Nat.zero_le k)
  have hW0 : 1 ≤ T.pl.Ufan 0 k 0 := by
    have h := hcur_eq 0 k 0 (Nat.zero_le k)
    have hs : T.pl.psi0 (0 + 1) * T.pl.varpiS 0 ^ 0 ≤ ∑ m ∈ Finset.Icc 0 k,
        T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 :=
      Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0)
        (fun m _ ↦ by have := (hpos m).1; positivity) (Finset.mem_Icc.2 ⟨le_rfl, Nat.zero_le k⟩)
    rw [← h, pow_zero, mul_one] at hs
    nlinarith [hψ1]
  have hWmono : ∀ m, T.pl.Ufan 0 k m ≤ T.pl.Ufan 0 k (m + 1) := fun m ↦ by
    have h := hshift 0 0 k m le_rfl (Nat.zero_le k)
    have hpos' := (hW.pos m).le
    nlinarith
  obtain ⟨aₖ, haₖ, hsm, -⟩ := hfan.smooth k hk
  have hτC : ContDiffOn ℝ ∞ (T.pl.tauTilt 0) (Icc (max aₖ 0) (T.pl.t (k + 1))) :=
    (hsm 0 (Nat.zero_le k)).1.mono (Icc_subset_Icc (le_max_left _ _) le_rfl)
  have hτrow : ∀ i ≤ a₁, ∀ x ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) x| ≤ Pτ * T.pl.Ufan 0 k i := by
    intro i hi x hx
    refine (hCt i hi k hk x ⟨hx.1.le, hx.2⟩ (hx.2.trans hT1T)).trans ?_
    rw [← hcur_eq 0 k i (Nat.zero_le k)]
    have hU0 := (hW.pos i).le
    calc Ct * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) ≤
          |Ct| * (T.pl.psi0 (0 + 1) * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hψ1; positivity)
      _ ≤ |Ct| * (1 * T.pl.Ufan 0 k i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hψ1le hU0) (abs_nonneg _)
      _ = Pτ * T.pl.Ufan 0 k i := by rw [one_mul]
  obtain ⟨LsK, LvK, hLsK0, hLvK0, hvC, hvrow, hxcDot, hcmps⟩ := hlay k hk
  have hstage := fanBridge_errG_base_rows_s_cyl_8_aux_stage T hB k a₁ hk1 h12
      (hψC k hk) (hxc (k + 1))
    (hcore k) hW hW0 hWmono (le_max_right _ _) (max_lt haₖ (htpos k hk)) hτC (abs_nonneg Ct) hτrow
    LsK LvK hLsK0 hLvK0 _ hvC hvrow hxcDot hCcmp0 hcmps (hc0 k hk) hN0 i hi t' ht'
  refine hstage.trans (le_of_eq ?_)
  have hψne : T.pl.psi0 1 ^ 2 ≠ 0 := pow_ne_zero 2 hψ1.ne'
  rw [div_mul_eq_mul_div, mul_div_assoc, div_self hψne, mul_one]
  ring

/-- From time rows of the weighted node velocities, the swirl gradient error of the base layer,
`siteG 0 - Theta 0 ξ 0`, is smooth and its time derivatives are at most `C ψ₀(1)² A_grad Ufan`. -/
theorem fanBridge_errG_base_rows_of_nodeVel (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (a₁ : ℕ) (ha₁ : a₁ ≤ a + 1)
    (hNV : ∃ Kc : ℝ, 1 ≤ Kc ∧ ∀ m, 1 ≤ m → ∃ Ls Ls' Lv Lv' : ℝ, 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
      Ls ≤ Kc * (envU Cg T n m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) ∧
      Ls' ≤ Kc * RndGrow Cg T n m ∧
      Lv ≤ Kc * LvPin Cg T m ∧ Lv' ≤ Kc * LvGrow Cg T m ∧
      (n ≤ (T.pl.P m).m0 → ∀ j' ≤ a₁, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0)
          (Ici 0) t‖ ≤ Ls ^ j' * Lv) ∧
        (t < T.pl.t m → ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤
          Ls' ^ (j' + 1) * Lv')) ∧
      (∀ j' ≤ a₁, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
        ‖iteratedDerivWithin j' (fun s ↦ T.cwt m s • T.pl.uL m s 0) (Ici 0) t‖ ≤ C))
    (htilt0' : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
          (Icc 0 (T.pl.t (k + 1)))) ∧
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i := by
  obtain ⟨hN0D, hϖ0⟩ := fanBridge_errG_base_rows_s_for_2_aux_numerics NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle
  exact fanBridge_errG_base_rows_of_nodeVel_aux_main NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4
      Kc hKc hNring hCg
    hNcutR n a a₁ (by omega) hNV hfan hxc htilt0'
    (fun Kc' hKc' Ls Lv Ls' Lv' hLs hLv hLs' hLv' ↦
      fanBridge_errG_base_rows_s_for_2_aux_cmp NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n Kc' hKc'
      Ls Lv Ls' Lv' hLs hLv hLs' hLv')
    hΘ.core0 hN0D hϖ0

/-- The base swirl gradient error rows, with the node velocity rows supplied by the site rows of the
tower. -/
theorem fanBridge_errG_base_rows (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (n a : ℕ) (ha : a ≤ n) (hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n)
    (hfan : FanBoundsR T a)
    (hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))))
    (a₁ : ℕ) (ha₁ : a₁ ≤ a + 1)
    (htilt0' : ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i) :
    (∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (fun s ↦ Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s)
          (Icc 0 (T.pl.t (k + 1)))) ∧
    ∃ C : ℝ, ∀ i ≤ a₁, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)), t' < T.pl.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteG T.pl 0 s - T.pl.Theta 0 s • T.pl.xi 0 s) (Ici 0) t'‖ ≤
        C * T.pl.psi0 1 ^ 2 * T.pl.Agrad 0 t' * T.pl.Ufan 0 k i :=
  fanBridge_errG_base_rows_of_nodeVel NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4 Kc hKc hNring hCg
    hNcutR hNreg n a ha hfan hxc a₁ ha₁ (hsites.nodeVel_rows (by omega)) htilt0'

end SolutionConstruction
end Ring
end EulerBlowup
