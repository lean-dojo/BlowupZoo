/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import EulerBlowup.SolutionConstruction.LayerRows.BaseFields.BaseRows
import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants
import EulerBlowup.SolutionConstruction.LayerRows.SiteRowsAbsorb
import EulerBlowup.Steering.TimeRows
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds
import CAS.CEGA

/-!
# Rows of the normal node component and supports of the designed fields

`nodeRelN_rows_zero` gives rows of order `0` and `1` of the normal node component
`⟨ξ_m, nodeRel m⟩`, with the pinned sizes `SndN` and `Rnd` after `t_m` and the growing sizes
`SndNGrow` before it, from scalar bounds on the younger layers' centre velocities. For the force
rows, all designed fields, the steering vorticity and the background swirl vanish outside the disc
of radius `R₀ + 10⁻⁷ r₀` (`forceRows_ring_succ_aux_vanish`), and each designed layer is jointly
smooth with velocity `K` applied to its vorticity (`forceRows_ring_succ_aux_layerK`). Uniform time
rows pass from `F` to `F / r` for fields vanishing near the axis
(`forceRows_ring_succ_aux_b_urDiv`).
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

/-- Scalar step for the size of the normal node component: the pinned and growing sizes fit under
`σ² N^(-1+11β/16)` and `N^(-1+23β/16) G²`. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_letterSize0_ba1 (N β G Gd κ σ : ℝ) (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G)
    (hG2 : G ^ 2 ≤ N ^ (β / 16)) (hGN : G ≤ N ^ (β / 4)) (hGd : Gd ≤ N ^ (7 / 16 * β) * G)
    (hκG : 1 ≤ κ * G)
    (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    N ^ (-1 + 3 / 2 * β) * G + N ^ (-(2 : ℝ)) ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) ∧
    N ^ (-1 + β) * Gd ≤ N ^ (-1 + 23 / 16 * β) * G ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  have rp : ∀ a c : ℝ, N ^ a * N ^ c = N ^ (a + c) := fun a c ↦ (Real.rpow_add hN0 a c).symm
  have he0 : 0 ≤ N ^ (-1 + 27 / 16 * β) := Real.rpow_nonneg hN0.le _
  constructor
  · have h1 : N ^ (-1 + 3 / 2 * β) * G * G ≤ N ^ (-1 + 27 / 16 * β) := by
      have hG3 : G ^ 2 ≤ N ^ (3 / 16 * β) :=
        hG2.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
      calc N ^ (-1 + 3 / 2 * β) * G * G = N ^ (-1 + 3 / 2 * β) * G ^ 2 := by ring
        _ ≤ N ^ (-1 + 3 / 2 * β) * N ^ (3 / 16 * β) :=
          mul_le_mul_of_nonneg_left hG3 (Real.rpow_nonneg hN0.le _)
        _ = N ^ (-1 + 27 / 16 * β) := by rw [rp]; congr 1; ring
    have h2 : N ^ (-(2 : ℝ)) * G ≤ N ^ (-1 + 27 / 16 * β) := by
      calc N ^ (-(2 : ℝ)) * G ≤ N ^ (-(2 : ℝ)) * N ^ (β / 4) := mul_le_mul_of_nonneg_left hGN
            (Real.rpow_nonneg hN0.le _)
        _ = N ^ (-2 + β / 4) := by rw [rp]
        _ ≤ N ^ (-1 + 27 / 16 * β) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hsplit : N ^ β * N ^ (-1 + 11 / 16 * β) = N ^ (-1 + 27 / 16 * β) := by
      rw [rp]; congr 1; ring
    have h3 : 3.2 * N ^ (-1 + 27 / 16 * β) ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * G := by
      have hc0 : 0 ≤ N ^ (-1 + 11 / 16 * β) := Real.rpow_nonneg hN0.le _
      calc 3.2 * N ^ (-1 + 27 / 16 * β) = 3.2 * (N ^ β * N ^ (-1 + 11 / 16 * β)) *
            1 := by rw [hsplit, mul_one]
        _ ≤ 3.2 * (N ^ β * N ^ (-1 + 11 / 16 * β)) * (κ * G) :=
            mul_le_mul_of_nonneg_left hκG (by positivity)
        _ = (3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * G := by ring
        _ ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσlo hc0) hG0.le
    have h4 : (N ^ (-1 + 3 / 2 * β) * G + N ^ (-(2 : ℝ))) * G ≤
        (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) * G := by
      linarith
    exact le_of_mul_le_mul_right h4 hG0
  · have h2 : G ≤ G ^ 2 := by nlinarith
    calc N ^ (-1 + β) * Gd ≤ N ^ (-1 + β) * (N ^ (7 / 16 * β) * G) := mul_le_mul_of_nonneg_left hGd
          (Real.rpow_nonneg hN0.le _)
      _ = N ^ (-1 + 23 / 16 * β) * G := by rw [← mul_assoc, rp]; congr 2; ring
      _ ≤ N ^ (-1 + 23 / 16 * β) * G ^ 2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)

/-- The normal component `⟨ξ_m, nodeRel m⟩` is at most `SndN T m` after `t_m` and at most
`SndNGrow Cg T m` before it. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_size0_ba1 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hΦP : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t m ≤ t →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) *
          T.gaugeL Cg m + T.pl.N m ^ (-(2 : ℝ)))
    (hΦG : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → t < T.pl.t m →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m) :
    ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ SndN T m) ∧
      (t < T.pl.t m → |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ SndNGrow Cg T m) := by
  intro m hm t ht htin
  have hκ := hT.kpos
  obtain ⟨hNe, -, -, hG4q, -, hunit⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle m hm
  obtain ⟨-, _, hG1, -⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hΘ.cg m hm
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N m := zero_lt_one.trans_le hN1
  have hβ := (T.pl.P m).β_pos
  have hGN : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := hG4q
  obtain ⟨hE1, hGpow⟩ := Snd_scale4_ring_aux_gaugePow_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
      hΘ.crle hΘ.cg 0 m hm
    (Snd_scale4_ring_aux_hE4 (Pr := Pr) Cg 0 (T.pl.P m).β)
  have hE8 : envU Cg T 0 m ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
    have hu := hunit 0 (Nat.zero_le _)
    have h13 : 0 < T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) := Real.rpow_pos_of_pos hN0 _
    have hpow : envU Cg T 0 m ^ (Tower.m0β (T.pl.P m).β + 1) ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := by
      have h1 : envU Cg T 0 m ^ (Tower.m0β (T.pl.P m).β + 1) ≤
          T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) / T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) :=
            (le_div_iff₀ h13).mpr hu
      have h2 : T.pl.N m ^ (-(3 / 2 * (T.pl.P m).β)) / T.pl.N m ^ (-(13 / 8 * (T.pl.P m).β)) =
          T.pl.N m ^ ((T.pl.P m).β / 8) := by
        rw [div_eq_iff h13.ne', ← Real.rpow_add hN0]; ring_nf
      rw [h2] at h1; exact h1
    calc envU Cg T 0 m = envU Cg T 0 m ^ 1 := (pow_one _).symm
      _ ≤ envU Cg T 0 m ^ (Tower.m0β (T.pl.P m).β + 1) := pow_le_pow_right₀ hE1 (by omega)
      _ ≤ _ := hpow
  have hG4N : T.gaugeL Cg m ^ 4 ≤ T.pl.N m ^ ((T.pl.P m).β / 8) := (hGpow 4 le_rfl).trans hE8
  have hG2N : T.gaugeL Cg m ^ 2 ≤ T.pl.N m ^ ((T.pl.P m).β / 16) := by
    have h1 : (T.gaugeL Cg m ^ 2) ^ 2 ≤ (T.pl.N m ^ ((T.pl.P m).β / 16)) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_mul_natCast hN0.le]; norm_num
      rw [show (T.pl.P m).β / 16 * 2 = (T.pl.P m).β / 8 by ring]; exact hG4N
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (Real.rpow_nonneg hN0.le _) two_ne_zero).mp h1
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIm : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older m hm (T.pl.t m) hIm m hm le_rfl
  obtain ⟨R, -, -, K₄, hH, -, -⟩ := hst
  obtain ⟨-, hgCrG, -⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η
      T hT hΘ.nreg hΘ.crle hΘ.cg m hm
  have hκG : 1 ≤ κc * T.gaugeL Cg m := by
    have h1 : ((T.pl.P m).gauge (Cr (T.pl.P m).β))⁻¹ ≤ κc := hH.gauge.kappa.2.2
    have hg1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := K₄.P_one.trans hH.gauge.P
    have h2 : 1 ≤ κc * (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
      have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hg1)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    exact h2.trans (mul_le_mul_of_nonneg_left hgCrG hκ.le)
  have hσlo : 3.2 * κc * T.pl.N m ^ (T.pl.P m).β ≤ T.pl.sigmaFlat m ^ 2 := by
    have hA := nodeRelN_deriv_bound_s_cyl_7_aux_AflatLower NStar Cr Cg K hK χ₀ hχ η T hT m hm
    have hNl : T.pl.N m = (T.pl.P m).N := by
      change (if m = 0 then T.pl.base.N0 else (T.pl.P m).N) = _; rw [ite_eq_right (by omega)]
    rw [hNl]
    have : T.pl.sigmaFlat m ^ 2 = κc * T.pl.Aflat m := by
      change Real.sqrt (κc * T.pl.Aflat m) ^ 2 = _
      rw [Real.sq_sqrt (mul_nonneg hκ.le
          (zero_le_one.trans (SolutionConstruction.fan_err_rows_aux_Aflat_ge
            NStar T.pl hT.toCore m)))]
    rw [this]; nlinarith [hκ.le]
  have hGd : T.gaugeL Cg m ≤ T.pl.N m ^ (7 / 16 * (T.pl.P m).β) * T.gaugeL Cg m :=
    le_mul_of_one_le_left (zero_le_one.trans hG1) (Real.one_le_rpow hN1 (by positivity))
  obtain ⟨hPk, hGr⟩ := nodeRelN_rows_zero_s_cyl_7_aux_letterSize0_ba1 (T.pl.N m) (T.pl.P m).β
      (T.gaugeL Cg m) (T.gaugeL Cg m) κc
    (T.pl.sigmaFlat m) hN1 hβ hG1 hG2N hGN hGd hκG hσlo
  refine ⟨fun hp ↦ (hΦP m hm t ht hp).trans ?_, fun hg ↦ (hΦG m hm t ht htin hg).trans ?_⟩
  · unfold SndN; exact hPk
  · unfold SndNGrow; exact hGr

/-- Scalar step for the younger layers: `K Ξ N^(-3)` fits under both normal row sizes when
`Ξ ≤ N rG G`. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_letterYoung0_ba1 (N β G κ σ Ξ rG K : ℝ) (hN : 1 ≤ N)
    (hβ : 0 < β) (hβ1 : β ≤ 1 / 80)
    (hG : 1 ≤ G) (hGN : G ≤ N ^ (β / 4)) (hκG : 1 ≤ κ * G) (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2)
    (hK : 0 ≤ K) (hrG : 0 ≤ rG) (hΞ : Ξ ≤ N * rG * G) :
    K * Ξ * N ^ (-(3 : ℝ)) ≤ (K * rG) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) ∧
    K * Ξ * N ^ (-(3 : ℝ)) ≤ (K * rG) * (N ^ (-1 + 23 / 16 * β) * G ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  have rp : ∀ a c : ℝ, N ^ a * N ^ c = N ^ (a + c) := fun a c ↦ (Real.rpow_add hN0 a c).symm
  have hN3 : 0 ≤ N ^ (-(3 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hN2 : N * N ^ (-(3 : ℝ)) = N ^ (-(2 : ℝ)) := by cas
  have hX : K * Ξ * N ^ (-(3 : ℝ)) ≤ (K * rG) * (G * N ^ (-(2 : ℝ))) := by
    calc K * Ξ * N ^ (-(3 : ℝ)) ≤ K * (N * rG * G) * N ^ (-(3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΞ hK) hN3
      _ = (K * rG) * (G * (N * N ^ (-(3 : ℝ)))) := by ring
      _ = (K * rG) * (G * N ^ (-(2 : ℝ))) := by rw [hN2]
  have hKr : 0 ≤ K * rG := mul_nonneg hK hrG
  have hG2 : G ^ 2 ≤ N ^ (β / 2) := by
    have h := pow_le_pow_left₀ hG0.le hGN 2
    rwa [← Real.rpow_natCast (N ^ (β / 4)) 2, ← Real.rpow_mul hN0.le, show β / 4 * ((2 : ℕ):ℝ) =
        β / 2 by push_cast; ring] at h
  constructor
  · refine hX.trans (mul_le_mul_of_nonneg_left ?_ hKr)
    have h1 : G * N ^ (-(2 : ℝ)) * G ≤ N ^ (-1 + 27 / 16 * β) := by
      calc G * N ^ (-(2 : ℝ)) * G = N ^ (-(2 : ℝ)) * G ^ 2 := by ring
        _ ≤ N ^ (-(2 : ℝ)) * N ^ (β / 2) :=
          mul_le_mul_of_nonneg_left hG2 (Real.rpow_nonneg hN0.le _)
        _ = N ^ (-2 + β / 2) := by rw [rp]
        _ ≤ N ^ (-1 + 27 / 16 * β) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have hsplit : N ^ β * N ^ (-1 + 11 / 16 * β) = N ^ (-1 + 27 / 16 * β) := by
      rw [rp]; congr 1; ring
    have h2 : N ^ (-1 + 27 / 16 * β) ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * G := by
      have hc0 : 0 ≤ N ^ (-1 + 11 / 16 * β) := Real.rpow_nonneg hN0.le _
      have he0 : 0 ≤ N ^ (-1 + 27 / 16 * β) := Real.rpow_nonneg hN0.le _
      calc N ^ (-1 + 27 / 16 * β) ≤ 3.2 * N ^ (-1 + 27 / 16 * β) * (κ * G) := by nlinarith
        _ = (3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β) * G := by rw [← hsplit]; ring
        _ ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) * G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσlo hc0) hG0.le
    exact le_of_mul_le_mul_right (h1.trans h2) hG0
  · refine hX.trans (mul_le_mul_of_nonneg_left ?_ hKr)
    have h1 : N ^ (-(2 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) :=
      Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have h2 : G ≤ G ^ 2 := by nlinarith
    calc G * N ^ (-(2 : ℝ)) = N ^ (-(2 : ℝ)) * G := by ring
      _ ≤ N ^ (-1 + 23 / 16 * β) * G ^ 2 := mul_le_mul h1 h2 hG0.le (Real.rpow_nonneg hN0.le _)

/-- Scalar step: the node velocity sizes `σ N^(-2+7β/4) G` and `R N^e G²` are at most
`(1 + Kσ) N^(-3/2)`. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_letterLv0_ba1 (N β G σ Kσ : ℝ)
    (hN : 1 ≤ N) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hG : 1 ≤ G) (hGN : G ≤ N ^ (β / 4)) (hKσ0 : 0 ≤ Kσ) (hσup : σ ≤ Kσ * Real.sqrt G * N ^ (β / 2))
    (R : ℝ) (hR : R ≤ N ^ (β / 8) + σ) :
    σ * N ^ (-2 + 7 / 4 * β) * G ≤ (1 + Kσ) * N ^ (-(3 / 2 : ℝ)) ∧
    ∀ e : ℝ, e ≤ -2 + 11 / 4 * β → R * N ^ e * G ^ 2 ≤ (1 + Kσ) * N ^ (-(3 / 2 : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < G := by linarith
  have rp : ∀ a c : ℝ, N ^ a * N ^ c = N ^ (a + c) := fun a c ↦ (Real.rpow_add hN0 a c).symm
  have h32 : 0 ≤ N ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hG2 : G ^ 2 ≤ N ^ (β / 2) := by
    have h := pow_le_pow_left₀ hG0.le hGN 2
    rwa [← Real.rpow_natCast (N ^ (β / 4)) 2, ← Real.rpow_mul hN0.le, show β / 4 * ((2 : ℕ):ℝ) =
        β / 2 by push_cast; ring] at h
  have hsqrt : Real.sqrt G ≤ G := Real.sqrt_le_iff.mpr ⟨hG0.le, by nlinarith⟩
  constructor
  · have h1 : σ * N ^ (-2 + 7 / 4 * β) * G ≤ Kσ * (N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) * G ^ 2) := by
      calc σ * N ^ (-2 + 7 / 4 * β) * G ≤
            (Kσ * Real.sqrt G * N ^ (β / 2)) * N ^ (-2 + 7 / 4 * β) * G := by gcongr
        _ ≤ (Kσ * G * N ^ (β / 2)) * N ^ (-2 + 7 / 4 * β) * G := by gcongr
        _ = Kσ * (N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) * G ^ 2) := by ring
    have h2 : N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) * G ^ 2 ≤ N ^ (-(3 / 2 : ℝ)) := by
      calc N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) * G ^ 2 ≤
            N ^ (β / 2) * N ^ (-2 + 7 / 4 * β) * N ^ (β / 2) :=
            mul_le_mul_of_nonneg_left hG2 (by positivity)
        _ = N ^ (-2 + 11 / 4 * β) := by rw [rp, rp]; congr 1; ring
        _ ≤ N ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    calc σ * N ^ (-2 + 7 / 4 * β) * G ≤
          Kσ * N ^ (-(3 / 2 : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left h2 hKσ0)
      _ ≤ (1 + Kσ) * N ^ (-(3 / 2 : ℝ)) := by nlinarith
  · intro e he
    have hG3 : G ^ 3 ≤ N ^ (3 / 4 * β) := by
      have h := pow_le_pow_left₀ hG0.le hGN 3
      rwa [← Real.rpow_natCast (N ^ (β / 4)) 3, ← Real.rpow_mul hN0.le, show β / 4 * ((3 : ℕ):ℝ) =
          3 / 4 * β by push_cast; ring] at h
    have h1 : N ^ (β / 8) * N ^ e * G ^ 2 ≤ N ^ (-(3 / 2 : ℝ)) := by
      calc N ^ (β / 8) * N ^ e * G ^ 2 ≤ N ^ (β / 8) * N ^ e * N ^ (β / 2) :=
            mul_le_mul_of_nonneg_left hG2 (by positivity)
        _ = N ^ (β / 8 + e + β / 2) := by rw [rp, rp]
        _ ≤ N ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    have h2 : σ * N ^ e * G ^ 2 ≤ Kσ * N ^ (-(3 / 2 : ℝ)) := by
      have h3 : σ * N ^ e * G ^ 2 ≤ Kσ * (N ^ (β / 2) * N ^ e * G ^ 3) := by
        calc σ * N ^ e * G ^ 2 ≤ (Kσ * Real.sqrt G * N ^ (β / 2)) * N ^ e * G ^ 2 := by gcongr
          _ ≤ (Kσ * G * N ^ (β / 2)) * N ^ e * G ^ 2 := by gcongr
          _ = Kσ * (N ^ (β / 2) * N ^ e * G ^ 3) := by ring
      have h4 : N ^ (β / 2) * N ^ e * G ^ 3 ≤ N ^ (-(3 / 2 : ℝ)) := by
        calc N ^ (β / 2) * N ^ e * G ^ 3 ≤ N ^ (β / 2) * N ^ e * N ^ (3 / 4 * β) :=
              mul_le_mul_of_nonneg_left hG3 (by positivity)
          _ = N ^ (β / 2 + e + 3 / 4 * β) := by rw [rp, rp]
          _ ≤ N ^ (-(3 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      exact h3.trans (mul_le_mul_of_nonneg_left h4 hKσ0)
    calc R * N ^ e * G ^ 2 ≤ (N ^ (β / 8) + σ) * N ^ e * G ^ 2 := by gcongr
      _ = N ^ (β / 8) * N ^ e * G ^ 2 + σ * N ^ e * G ^ 2 := by ring
      _ ≤ N ^ (-(3 / 2 : ℝ)) + Kσ * N ^ (-(3 / 2 : ℝ)) := add_le_add h1 h2
      _ = (1 + Kσ) * N ^ (-(3 / 2 : ℝ)) := by ring

/-- The younger layers' centre velocities projected on `ξ_m` sum to at most
`2 Kv (1 + Kσ) |ξ_m| N_m^(-3)`. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_young0_ba1 (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (Kσ : ℝ) (hKσ0 : 0 ≤ Kσ)
    (hKσ : ∀ m, 1 ≤ m → 10 / T.pl.psi0 m ≤ T.gaugeL Cg m →
      T.pl.sigmaFlat m ≤ Kσ * Real.sqrt (T.gaugeL Cg m) * T.pl.N m ^ ((T.pl.P m).β / 2))
    (Kv : ℝ) (hKv : 1 ≤ Kv)
    (hnodeVel0 : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l)) :
    ∀ m, 1 ≤ m → ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      |∑ l ∈ Finset.Ico (m + 1) (k + 2),
        (if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)| ≤
        2 * (Kv * (1 + Kσ)) * ‖T.pl.xi m t‖ * T.pl.N m ^ (-(3 : ℝ)) := by
  intro m hm k t ht _
  have hcur := (SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1
  have hKv0 : 0 ≤ Kv := zero_le_one.trans hKv
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hlayer : ∀ l, 1 ≤ l → Kv * LvPin Cg T l ≤ Kv * (1 + Kσ) * T.pl.N l ^ (-(3 / 2 : ℝ)) ∧
      Kv * SndGrow Cg T 0 l ≤ Kv * (1 + Kσ) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
    intro l hl
    obtain ⟨hNe, -, -, hG4q, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
    obtain ⟨-, -, hG1, -⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hΘ.cg l hl
    have hN1 : 1 ≤ T.pl.N l := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hβ := (T.pl.P l).β_pos
    obtain ⟨-, hβ80, -⟩ := (hT.state l hl).1.beta_dyadic l l hl le_rfl le_rfl
    have hGN : T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := hG4q
    have hIl : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
    obtain ⟨-, -, hst, -, -⟩ := hT.older l hl (T.pl.t l) hIl l hl le_rfl
    obtain ⟨R, -, -, K₄, hH, -, -⟩ := hst
    obtain ⟨-, hgCrG, -⟩ := timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ
        η T hT hΘ.nreg hΘ.crle hΘ.cg l hl
    have hγ : 10 / T.pl.psi0 l ≤ T.gaugeL Cg l := le_trans hH.gauge.gammaStar hgCrG
    have hσup := hKσ l hl hγ
    have hσ0 : 0 ≤ T.pl.sigmaFlat l := (hcur l).2.2.le
    obtain ⟨-, -, -, -, -, -, -, -, _, hE8, _, hψ1, -⟩ :=
      nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ 0 l hl
        (Nat.zero_le _) hγ
    have hR : Rnd Cg T 0 l ≤ T.pl.N l ^ ((T.pl.P l).β / 8) + T.pl.sigmaFlat l := by
      unfold Rnd
      refine add_le_add hE8 ?_
      calc T.pl.psi0 (l + 1) * T.pl.sigmaFlat l ≤
            1 * T.pl.sigmaFlat l := mul_le_mul_of_nonneg_right hψ1 hσ0
        _ = _ := one_mul _
    obtain ⟨hP, hG⟩ := nodeRelN_rows_zero_s_cyl_7_aux_letterLv0_ba1 (T.pl.N l) (T.pl.P l).β
        (T.gaugeL Cg l) (T.pl.sigmaFlat l) Kσ
      hN1 hβ hβ80 hG1 hGN hKσ0 hσup (Rnd Cg T 0 l) hR
    constructor
    · unfold LvPin
      calc Kv * (T.pl.sigmaFlat l * T.pl.N l ^ (-2 + 7 / 4 * (T.pl.P l).β) * T.gaugeL Cg l)
          ≤ Kv * ((1 + Kσ) * T.pl.N l ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hP hKv0
        _ = _ := by ring
    · unfold SndGrow
      rw [show Kv * (1 + Kσ) * T.pl.N l ^ (-(3 / 2 : ℝ)) =
          Kv * ((1 + Kσ) * T.pl.N l ^ (-(3 / 2 : ℝ))) by ring]
      refine mul_le_mul_of_nonneg_left (hG _ ?_) hKv0
      linarith [hβ.le]
  have hterm : ∀ l ∈ Finset.Ico (m + 1) (k + 2),
      |(if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)| ≤
        ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
    intro l hl
    obtain ⟨hml, -⟩ := Finset.mem_Ico.mp hl
    have hl1 : 1 ≤ l := by omega
    obtain ⟨hPin, hGrow⟩ := hlayer l hl1
    have hN0 : 0 ≤ T.pl.N l := by
      obtain ⟨hNe, -⟩ := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT
          hΘ.nreg hΘ.crle l hl1
      exact (Real.exp_pos 1).le.trans hNe
    have hRHS0 : 0 ≤ ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by positivity
    split_ifs with hin
    · rcases eq_or_lt_of_le hin with heq | hlt
      · have hman := ((hT.state l hl1).1.man_mem l hl1 le_rfl).1
        have hw : T.cwt l t = 0 := by
          unfold Tower.TowerData.cwt
          rw [ite_eq_right (by omega)]
          refine T.chiK_eq_zero_of_le_manStart (l - 1) t (hcur (l - 1)).2.1.le ?_
          rw [Nat.sub_add_cancel hl1, ← heq]
          exact le_of_lt hman
        rw [hw, zero_mul, abs_zero]; exact hRHS0
      · have hv := hnodeVel0 l hl1 t ht hlt
        have hcs : |T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0)| ≤
            ‖T.pl.xi m t‖ * ‖T.cwt l t • T.pl.uL l t 0‖ := by
          rw [← real_inner_smul_right]; exact abs_real_inner_le_norm _ _
        refine hcs.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rcases le_or_gt (T.pl.t l) t with hp | hg
        · exact (hv.1 hp).trans hPin
        · exact (hv.2 hg).trans hGrow
    · rw [abs_zero]; exact hRHS0
  have hlad : ∀ l, 1 ≤ l → T.pl.N l ^ 2 ≤ T.pl.N (l + 1) ∧ Real.exp 1 ≤ T.pl.N l := by
    intro l hl
    obtain ⟨-, -, -, h2⟩ := (hT.state (l + 1) (by omega)).1.S7_gauge l hl le_rfl
    obtain ⟨hNe, -⟩ := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle l hl
    obtain ⟨hNe', -⟩ := Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle
        (l + 1) (by omega)
    have hl0 : 0 < T.pl.N l := (Real.exp_pos 1).trans_le hNe
    have hl0' : 0 < T.pl.N (l + 1) := (Real.exp_pos 1).trans_le hNe'
    refine ⟨?_, hNe⟩
    have : Real.log (T.pl.N l ^ 2) ≤ Real.log (T.pl.N (l + 1)) := by
      rw [Real.log_pow]; push_cast; linarith
    exact (Real.log_le_log_iff (by positivity) hl0').mp this
  have hNnn : ∀ l, 0 ≤ T.pl.N l := by
    intro l
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      change 0 ≤ (if (0 : ℕ) = 0 then T.pl.base.N0 else (T.pl.P 0).N)
      rw [ite_eq_left rfl]; exact T.pl.base.N0_pos.le
    · exact (Real.exp_pos 1).le.trans (hlad l h).2
  have hgeo := nodeRelN_deriv_bound_s_cyl_7_aux_geomSumIco (fun l ↦ T.pl.N l ^ (-(3 / 2 : ℝ))) m
      (T.pl.N m ^ (-(3 : ℝ)))
    (fun l ↦ Real.rpow_nonneg (hNnn l) _)
    (by
      obtain ⟨hsq, hNe⟩ := hlad m hm
      have hm0 : 0 < T.pl.N m := (Real.exp_pos 1).trans_le hNe
      have hm1 : 0 < T.pl.N (m + 1) := lt_of_lt_of_le (by positivity) hsq
      change T.pl.N (m + 1) ^ (-(3 / 2 : ℝ)) ≤ T.pl.N m ^ (-(3 : ℝ))
      rw [Real.rpow_neg hm1.le, Real.rpow_neg hm0.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hm0 _) ?_
      calc T.pl.N m ^ (3 : ℝ) = (T.pl.N m ^ 2) ^ (3 / 2 : ℝ) := by cas
        _ ≤ T.pl.N (m + 1) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq (by norm_num))
    (by
      intro l hl
      obtain ⟨hsq, hNe⟩ := hlad l (by omega)
      have hl0 : 0 < T.pl.N l := (Real.exp_pos 1).trans_le hNe
      have hl1 : 0 < T.pl.N (l + 1) := lt_of_lt_of_le (by positivity) hsq
      change T.pl.N (l + 1) ^ (-(3 / 2 : ℝ)) ≤ T.pl.N l ^ (-(3 / 2 : ℝ)) / 2
      have h1 : T.pl.N (l + 1) ^ (-(3 / 2 : ℝ)) ≤ (T.pl.N l ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hl1.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hsq (by norm_num))
      have h2 : (T.pl.N l ^ 2) ^ (-(3 / 2 : ℝ)) =
          T.pl.N l ^ (-(3 / 2 : ℝ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_add hl0]; norm_num
      have h3 : T.pl.N l ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg hl0.le]
        have h4 : (2 : ℝ) ≤ T.pl.N l ^ (3 / 2 : ℝ) := by
          have h5 : Real.exp 1 ≤ T.pl.N l ^ (3 / 2 : ℝ) := by
            calc Real.exp 1 ≤ T.pl.N l := hNe
              _ = T.pl.N l ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ T.pl.N l ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le
                    (le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe) (by norm_num)
          have := Real.add_one_le_exp (1 : ℝ); linarith
        rw [one_div]; exact inv_anti₀ (by norm_num) h4
      calc T.pl.N (l + 1) ^ (-(3 / 2 : ℝ)) ≤
            T.pl.N l ^ (-(3 / 2 : ℝ)) * T.pl.N l ^ (-(3 / 2 : ℝ)) := h1.trans (le_of_eq h2)
        _ ≤ T.pl.N l ^ (-(3 / 2 : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hl0.le _)
        _ = _ := by ring) (k + 2)
  have hS0 : 0 ≤ ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) := by positivity
  calc |∑ l ∈ Finset.Ico (m + 1) (k + 2),
        (if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)|
      ≤ ∑ l ∈ Finset.Ico (m + 1) (k + 2),
        |(if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.Ico (m + 1) (k + 2), ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) * T.pl.N l ^
        (-(3 / 2 : ℝ)) := Finset.sum_le_sum hterm
    _ = ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) * ∑ l ∈ Finset.Ico (m + 1) (k + 2),
        T.pl.N l ^ (-(3 / 2 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ‖T.pl.xi m t‖ * (Kv * (1 + Kσ)) * (2 * T.pl.N m ^ (-(3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hgeo hS0
    _ = 2 * (Kv * (1 + Kσ)) * ‖T.pl.xi m t‖ * T.pl.N m ^ (-(3 : ℝ)) := by ring

/-- `N^(-2)` is below both normal row sizes `σ² N^(-1+11β/16)` and `N^(-1+23β/16) G²`. -/
private theorem nodeRelN_rows_zero_s_cyl_7_aux_letterN2_nr1 (N β G κ σ : ℝ) (hN : 1 ≤ N)
    (hβ : 0 < β) (hG : 1 ≤ G)
    (hκ : 0 < κ) (hκG : 1 ≤ κ * G) (hGN : G ≤ N ^ (β / 4)) (hσlo : 3.2 * κ * N ^ β ≤ σ ^ 2) :
    N ^ (-(2 : ℝ)) ≤ σ ^ 2 * N ^ (-1 + 11 / 16 * β) ∧
    N ^ (-(2 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) * G ^ 2 := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have rp : ∀ a c : ℝ, N ^ a * N ^ c = N ^ (a + c) := fun a c ↦ (Real.rpow_add hN0 a c).symm
  have rle : ∀ a c : ℝ, a ≤ c → N ^ a ≤ N ^ c := fun a c h ↦ Real.rpow_le_rpow_of_exponent_le hN h
  have rpos : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hN0 a
  constructor
  · calc N ^ (-(2 : ℝ)) = N ^ (-(2 : ℝ)) * 1 := (mul_one _).symm
      _ ≤ N ^ (-(2 : ℝ)) * (κ * G) := mul_le_mul_of_nonneg_left hκG (rpos _).le
      _ ≤ N ^ (-(2 : ℝ)) * (κ * N ^ (β / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGN hκ.le) (rpos _).le
      _ = κ * (N ^ (-(2 : ℝ)) * N ^ (β / 4)) := by ring
      _ = κ * N ^ (-(2 : ℝ) + β / 4) := by rw [rp]
      _ ≤ κ * N ^ (β + (-1 + 11 / 16 * β)) :=
        mul_le_mul_of_nonneg_left (rle _ _ (by linarith)) hκ.le
      _ = (1 / 3.2) * ((3.2 * κ * N ^ β) * N ^ (-1 + 11 / 16 * β)) := by rw [← rp]; ring
      _ ≤ (1 / 3.2) * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσlo (rpos _).le) (by norm_num)
      _ ≤ 1 * (σ ^ 2 * N ^ (-1 + 11 / 16 * β)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg σ) (rpos _).le)
      _ = _ := one_mul _
  · calc N ^ (-(2 : ℝ)) ≤ N ^ (-1 + 23 / 16 * β) := rle _ _ (by linarith)
      _ = N ^ (-1 + 23 / 16 * β) * 1 := (mul_one _).symm
      _ ≤ N ^ (-1 + 23 / 16 * β) * G ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hG) (rpos _).le

/-- Rows of order `0` and `1` of the normal node component `⟨ξ_m, nodeRel m⟩`, with the pinned sizes
`SndN`, `Rnd` after `t_m` and the growing sizes `SndNGrow`, `RndGrow` before it. -/
theorem nodeRelN_rows_zero (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hΦP : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.t m ≤ t →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + 3 / 2 * (T.pl.P m).β) *
          T.gaugeL Cg m + T.pl.N m ^ (-(2 : ℝ)))
    (hΦG : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → t < T.pl.t m →
      |inner ℝ (T.pl.xi m t) (T.nodeRel m t)| ≤ T.pl.N m ^ (-1 + (T.pl.P m).β) * T.gaugeL Cg m)
    (hnodeVel0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn l < t →
      (T.pl.t l ≤ t → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * LvPin Cg T l) ∧
      (t < T.pl.t l → ‖T.cwt l t • T.pl.uL l t 0‖ ≤ Kv * SndGrow Cg T 0 l))
    (hnodeVelN0 : ∃ Kv : ℝ, 1 ≤ Kv ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      (T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
          Kv * (SndN T m * Rnd Cg T 0 m)) ∧
      (t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
          Kv * (SndNGrow Cg T m * RndGrow Cg T 0 m)))
    (hTay0 : ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      |inner ℝ (T.pl.xi m t) ((T.nbg m t).U t (-T.nodeRel m t) - (T.nbg m t).U t 0 -
          fderiv ℝ ((T.nbg m t).U t) 0 (-T.nodeRel m t))| ≤
        Kt * T.pl.N m ^ (-(2 : ℝ))) :
    ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', j' ≤ 0 + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
          ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
          (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndN T m) * (Kn * Rnd Cg T 0 m) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
          (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndNGrow Cg T m) * (Kn * RndGrow Cg T 0 m) ^ j') := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hcur := (SolutionConstruction.fan_currency NStar T.pl hT.toCore).2.2.1
  obtain ⟨Kv, hKv, hV⟩ := hnodeVel0
  obtain ⟨Kw, hKw, hOwn⟩ := hnodeVelN0
  obtain ⟨Kt, hKt0, hTayH⟩ := hTay0
  obtain ⟨Kσ, hKσ0, hKσ⟩ :=
    Snd_scale4_ring_aux_sigma_sharp NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg hΘ.crle hΘ.cg
  have hKw0 : 0 ≤ Kw := zero_le_one.trans hKw
  obtain ⟨KY, hKY⟩ : ∃ x : ℝ, x = 2 * (Kv * (1 + Kσ)) * 1 := ⟨_, rfl⟩
  have hKY0 : 0 ≤ KY := by rw [hKY]; positivity
  obtain ⟨Kn, hKnDef⟩ : ∃ x : ℝ, x = Kt + KY + Kw + 1 := ⟨_, rfl⟩
  have hKn1 : 1 ≤ Kn := by rw [hKnDef]; linarith
  have hKn0 : 0 ≤ Kn := zero_le_one.trans hKn1
  have hsum : Kt + KY + Kw ≤ Kn := by rw [hKnDef]; linarith
  refine ⟨Kn, hKn1, ?_⟩
  intro m hm j' hj' hj'cap t ht htIn
  obtain ⟨k, _, hk2⟩ := nodeVelW2_prefix_aux_locate NStar Cr Cg T hT t ht
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = max (k + 1) m := ⟨_, rfl⟩
  have hk₁m : m ≤ k₁ := by rw [hk₁]; exact le_max_right _ _
  have hk₁k : k + 1 ≤ k₁ := by rw [hk₁]; exact le_max_left _ _
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = T.pl.t k₁ := ⟨_, rfl⟩
  have hτI : τ ∈ T.pl.I k₁ := by
    rw [hτdef]; exact ⟨le_rfl, hSF.t_strictMono.monotone (Nat.le_succ _)⟩
  have htτ : t < τ := by rw [hτdef]; exact hk2.trans_le (hSF.t_strictMono.monotone hk₁k)
  obtain ⟨R, hKin, _, K₃, hRH3, hGl3, -⟩ := (hT.older k₁ (hm.trans hk₁m) τ hτI m hm hk₁m).2.2.1
  obtain ⟨K₄, _, -, -, -, hRH, _, _⟩ :=
    timeReg_layer_ampRows_ring_s_pot_12_aux_kinConstRaise R K₃ (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hRH3 hGl3
  obtain ⟨_, hgCrG, hG1⟩ :=
    timeReg_layer_ampRows_ring_s_cyl_6_aux_gaugeCr_le NStar Cr Cg K hK χ₀ hχ η T hT hΘ.nreg
        hΘ.crle hΘ.cg m hm
  have hγm : 10 / T.pl.psi0 m ≤ T.gaugeL Cg m := le_trans hRH.gauge.gammaStar hgCrG
  obtain ⟨hN1, hβ, hβ80, -, -, hGN4, _, -, -, -, -, -, hσlo⟩ :=
    nodeRelN_deriv_bound_s_cyl_7_aux_layerFacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ 0 m hm
      (Nat.zero_le _) hγm
  have hκ := hT.kpos
  have hκG : 1 ≤ κc * T.gaugeL Cg m := by
    have h1 : ((T.pl.P m).gauge (Cr (T.pl.P m).β))⁻¹ ≤ κc := hRH.gauge.kappa.2.2
    have hg1 : 1 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := K₄.P_one.trans hRH.gauge.P
    have h2 : 1 ≤ κc * (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
      have := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hg1)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    exact h2.trans (mul_le_mul_of_nonneg_left hgCrG hT.kpos.le)
  have hN0 : 0 < T.pl.N m := zero_lt_one.trans_le hN1
  have hSndN0 : 0 ≤ SndN T m := by
    unfold SndN; exact mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hN0 _).le
  have hSndNG0 : 0 ≤ SndNGrow Cg T m := by
    unfold SndNGrow
    exact mul_nonneg (Real.rpow_pos_of_pos hN0 _).le (pow_nonneg (zero_le_one.trans hG1) 2)
  have hRnd1 : 1 ≤ Rnd Cg T 0 m := one_le_Rnd NStar Cr Cg T hT hΘ.cg 0 m hm
  have hRG1 : 1 ≤ RndGrow Cg T 0 m := by
    unfold RndGrow
    exact one_le_mul_of_one_le_of_one_le hRnd1 (Real.one_le_rpow hN1 (by positivity))
  rcases (by omega : j' = 0 ∨ j' = 1) with rfl | rfl
  · have hA := nodeRelN_rows_zero_s_cyl_7_aux_size0_ba1 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΦP
        hΦG m hm t ht htIn
    simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
    exact ⟨fun hpark ↦ (hA.1 hpark).trans (le_mul_of_one_le_left hSndN0 hKn1),
      fun hgrow ↦ (hA.2 hgrow).trans (le_mul_of_one_le_left hSndNG0 hKn1)⟩
  · simp only [pow_one]
    obtain ⟨kφ, hkφ⟩ : ∃ kφ : ℕ, kφ = max k 1 := ⟨_, rfl⟩
    have hkφ1 : 1 ≤ kφ := by rw [hkφ]; exact le_max_right _ _
    have hkkφ : k ≤ kφ := by rw [hkφ]; exact le_max_left _ _
    have hmk : m - 1 ≤ k := by
      by_contra hc; push Not at hc
      have : T.pl.t (k + 1) ≤ T.pl.tIn m :=
        hSF.t_strictMono.monotone (by change k + 1 ≤ m - 1; omega)
      linarith
    have hmkφ : m ≤ kφ + 1 := by omega
    have htkφ : t < T.pl.t (kφ + 1) := hk2.trans_le (hSF.t_strictMono.monotone (by omega))
    have hder := nodeRelN_deriv_bound_s_cyl_7_aux_phiDeriv NStar Cr Cg K hK χ₀ hχ η T hT kφ hkφ1 m
        hm hmkφ t ⟨htIn, htkφ⟩
    rw [nodeRelN_deriv_bound_s_cyl_7_aux_phiValue NStar Cr Cg K hK χ₀ hχ η T hT hΘ kφ m hm t t
        ⟨htIn, ht.2⟩ le_rfl hmkφ] at hder
    have hD1 := hder.derivWithin (uniqueDiffOn_Ici (T.pl.tIn m) t htIn)
    rw [iteratedDerivWithin_one, hD1,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : m < kφ + 2), ite_eq_left htIn]
    have hN2 := nodeRelN_rows_zero_s_cyl_7_aux_letterN2_nr1 (T.pl.N m) (T.pl.P m).β (T.gaugeL Cg m)
        κc (T.pl.sigmaFlat m)
      hN1 hβ hG1 hκ hκG hGN4 hσlo
    have hTayV := hTayH m hm t ht htIn
    have hT_P : |inner ℝ (T.pl.xi m t) ((T.nbg m t).U t (-T.nodeRel m t) - (T.nbg m t).U t 0 -
        fderiv ℝ ((T.nbg m t).U t) 0 (-T.nodeRel m t))| ≤
        Kt * SndN T m := hTayV.trans (mul_le_mul_of_nonneg_left hN2.1 hKt0)
    have hT_G : |inner ℝ (T.pl.xi m t) ((T.nbg m t).U t (-T.nodeRel m t) - (T.nbg m t).U t 0 -
        fderiv ℝ ((T.nbg m t).U t) 0 (-T.nodeRel m t))| ≤
        Kt * SndNGrow Cg T m := hTayV.trans (mul_le_mul_of_nonneg_left hN2.2 hKt0)
    have hYV := nodeRelN_rows_zero_s_cyl_7_aux_young0_ba1 NStar Cr Cg K hK χ₀ hχ η T hT hΘ Kσ hKσ0
        hKσ Kv hKv hV m hm kφ t ht htIn
    have hξt : ‖T.pl.xi m t‖ ≤ T.pl.N m * 1 * T.gaugeL Cg m := by
      have hst := (hRH.stretch t ⟨htIn, htτ.le⟩).2
      have hγ' : 10 / (T.pl.P m).psi0 ≤ T.gaugeL Cg m := le_trans hRH.gauge.gammaStar hgCrG
      have hxiN : ‖T.pl.xiN m t‖ ≤ T.gaugeL Cg m := by
        rw [hKin.xiN_eq t ⟨htIn, htτ.le⟩]
        calc ‖R.xiN t‖ ≤ 6.5 / (T.pl.P m).psi0 := hst
          _ = 0.65 * (10 / (T.pl.P m).psi0) := by ring
          _ ≤ 0.65 * T.gaugeL Cg m := mul_le_mul_of_nonneg_left hγ' (by norm_num)
          _ ≤ 1 * T.gaugeL Cg m := mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hG1)
          _ = _ := one_mul _
      have hfun : T.pl.xi m t = T.pl.N m • T.pl.xiN m t := rfl
      calc ‖T.pl.xi m t‖ = ‖T.pl.N m • T.pl.xiN m t‖ := by rw [hfun]
        _ = T.pl.N m * ‖T.pl.xiN m t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hN0.le]
        _ ≤ T.pl.N m * T.gaugeL Cg m := mul_le_mul_of_nonneg_left hxiN hN0.le
        _ = _ := by ring
    have hLY := nodeRelN_rows_zero_s_cyl_7_aux_letterYoung0_ba1 (T.pl.N m) (T.pl.P m).β
        (T.gaugeL Cg m) κc (T.pl.sigmaFlat m)
      ‖T.pl.xi m t‖ 1 (2 * (Kv * (1 + Kσ))) hN1 hβ hβ80 hG1 hGN4 hκG hσlo (by positivity)
        zero_le_one hξt
    rw [← hKY] at hLY
    have hY_P : |∑ l ∈ Finset.Ico (m + 1) (kφ + 2),
        (if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)| ≤
        KY * SndN T m := hYV.trans hLY.1
    have hY_G : |∑ l ∈ Finset.Ico (m + 1) (kφ + 2),
        (if T.pl.tIn l ≤ t then T.cwt l t * inner ℝ (T.pl.xi m t) (T.pl.uL l t 0) else 0)| ≤
        KY * SndNGrow Cg T m := hYV.trans hLY.2
    have hman := (hT.state m hm).1.man_mem m hm le_rfl
    have hcwt0 : t ≤ T.pl.manStart m → T.cwt m t = 0 := fun hle ↦ by
      have h1 : T.cwt m t = T.chiK (m - 1) t := by
        unfold Tower.TowerData.cwt; rw [ite_eq_right (by omega)]
      have hm1 : m - 1 + 1 = m := by omega
      rw [h1]
      exact T.chiK_eq_zero_of_le_manStart (m - 1) t (hcur (m - 1)).2.1.le (by rw [hm1]; exact hle)
    have htInman : T.pl.tIn m < T.pl.manStart m := hman.1
    have hO_P : T.pl.t m ≤ t → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
        Kw * (SndN T m * Rnd Cg T 0 m) :=
      fun hpark ↦ (hOwn m hm t ht (lt_of_lt_of_le (htInman.trans hman.2) hpark)).1 hpark
    have hO_G : t < T.pl.t m → |T.cwt m t * inner ℝ (T.pl.xi m t) (T.pl.uL m t 0)| ≤
        Kw * (SndNGrow Cg T m * RndGrow Cg T 0 m) := by
      intro hgrow
      rcases eq_or_lt_of_le htIn with heq | hlt
      · rw [hcwt0 (by rw [← heq]; exact htInman.le), zero_mul, abs_zero]
        exact mul_nonneg hKw0 (mul_nonneg hSndNG0 (zero_le_one.trans hRG1))
      · exact (hOwn m hm t ht hlt).2 hgrow
    have htri : ∀ A B C : ℝ, |-A - (B + C)| ≤ |A| + |B| + |C| := fun A B C ↦ by
      have h1 : -A - (B + C) = -(A + (B + C)) := by ring
      rw [h1, abs_neg]
      calc |A + (B + C)| ≤ |A| + |B + C| := abs_add_le _ _
        _ ≤ |A| + (|B| + |C|) := add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    have hfin : ∀ S Rt : ℝ, 0 ≤ S → 1 ≤ Rt → Kt * S + Kw * (S * Rt) + KY * S ≤
        Kn * S * (Kn * Rt) := by
      intro S Rt hS0 hR1
      have hR0 : 0 ≤ Rt := zero_le_one.trans hR1
      have hSR : S ≤ S * Rt := le_mul_of_one_le_right hS0 hR1
      calc Kt * S + Kw * (S * Rt) + KY * S ≤ Kt * (S * Rt) + Kw * (S * Rt) + KY * (S * Rt) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hSR hKt0) le_rfl)
              (mul_le_mul_of_nonneg_left hSR hKY0)
        _ = (Kt + KY + Kw) * S * Rt := by ring
        _ ≤ Kn * S * Rt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hS0) hR0
        _ ≤ Kn * S * (Kn * Rt) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR0 hKn1) (mul_nonneg hKn0 hS0)
    constructor
    · intro hpark
      refine (htri _ _ _).trans ?_
      exact (add_le_add (add_le_add hT_P (hO_P hpark)) hY_P).trans (hfin _ _ hSndN0 hRnd1)
    · intro hgrow
      refine (htri _ _ _).trans ?_
      exact (add_le_add (add_le_add hT_G (hO_G hgrow)) hY_G).trans (hfin _ _ hSndNG0 hRG1)

/-- Every time before `Tstar` lies before some stage time `t k` with `k ≥ 1`. -/
theorem forceRows_ring_succ_aux_stage (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (t : ℝ) (ht : t < T.pl.Tstar) : ∃ k, 1 ≤ k ∧
    t < T.pl.t k := by
  obtain ⟨hbdd, _, -⟩ := Tstar_finite NStar Cr Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.pl.t k₀ := by
    unfold Tower.TowerData.Tstar at ht; exact (lt_ciSup_iff hbdd).1 ht
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  exact ⟨k₀ + 1, by omega, hk₀.trans (hsm (Nat.lt_succ_self k₀))⟩

/-- Smoothness on every `[0, τ] × H` with `τ < Tst` gives smoothness on `[0, Tst) × H`. -/
theorem forceRows_ring_succ_aux_localH {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (Tst : ℝ) (H : Set R2) (F : ℝ × R2 → F')
    (h : ∀ τ : ℝ, 0 < τ → τ < Tst → ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ H)) :
    ContDiffOn ℝ ∞ F (Ico 0 Tst ×ˢ H) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have htτ : t < (t + Tst) / 2 := by linarith [ht.2]
  have hτT : (t + Tst) / 2 < Tst := by linarith [ht.2]
  have hc := h ((t + Tst) / 2) (by linarith [ht.1]) hτT (t, x) ⟨⟨ht.1, htτ.le⟩, hx⟩
  refine hc.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨Iio ((t + Tst) / 2) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨htτ, mem_univ _⟩, ?_⟩
  rintro ⟨s, y⟩ ⟨⟨hs1, -⟩, ⟨hs2, hy⟩⟩
  exact ⟨⟨hs2.1, le_of_lt hs1⟩, hy⟩

/-- `R₀ + 10⁻⁷ r₀ < r₀`. -/
theorem forceRows_ring_succ_aux_R0lt (g : RingGeom) : g.R₀ + 1e-7 * g.r₀ < g.r₀ := by
  have h₁ := g.R₀_le; have h₂ := g.r₀_pos; linarith

/-- The velocity law maps the zero vorticity to the zero velocity. -/
private theorem forceRows_ring_succ_aux_K0 (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) :
    K (fun _ ↦ (0 : ℝ)) = 0 := by
  have h0 : Ring3D.AdmSrc g.r₀ (fun _ : R2 ↦ (0 : ℝ)) := by
    have ht : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.mpr rfl
    exact ⟨contDiff_const, by rw [HasCompactSupport, ht]; exact isCompact_empty,
        by rw [ht]; exact empty_subset _⟩
  have h := hK.linear (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 0 h0 h0
  simp only [zero_smul, add_zero] at h
  exact h

/-- For a vorticity smooth in `(t, x)` and supported in the disc of radius `R₀ + 10⁻⁷ r₀`, `K ω` is
smooth in `(t, x)` on the half-plane. -/
theorem forceRows_ring_succ_aux_Ksmooth (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) (Tst : ℝ)
    (Om : ℝ → R2 → ℝ) (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 Tst, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K (Om z.1) z.2) (Ico 0 Tst ×ˢ Ring3D.halfPlane g.r₀) :=
  (hK.param Tst _ (forceRows_ring_succ_aux_R0lt g) Om hOm hsupp).1

/-- `dtj (j + 1) F` is the time derivative of `dtj j F`. -/
theorem forceRows_ring_succ_aux_dtj_succ (j : ℕ) (F : ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    SolutionConstruction.Designed.dtj (j + 1) F t x =
      pdt (SolutionConstruction.Designed.dtj j F) t x := by
  unfold SolutionConstruction.Designed.dtj pdt
  rw [iteratedDerivWithin_succ]

/-- A function vanishing outside a disc for all times has vanishing time and space derivatives
there. -/
theorem forceRows_ring_succ_aux_flat (Tst R : ℝ) (F : ℝ → R2 → ℝ)
    (h : ∀ t ∈ Ico 0 Tst, ∀ y : R2, R < ‖y‖ → F t y = 0) :
    ∀ t ∈ Ico 0 Tst, ∀ y : R2, R < ‖y‖ → pdt F t y = 0 ∧ ∀ i : Fin 2, pd i (F t) y = 0 := by
  intro t ht y hy
  constructor
  · unfold pdt
    have hev : (fun τ ↦ F τ y) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
      have hmem : Ico 0 Tst ∈ 𝓝[Ici 0] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun τ hτ ↦
          ⟨hτ.1, hτ.2⟩
      filter_upwards [hmem] with τ hτ using h τ hτ y hy
    rw [hev.derivWithin_eq (h t ht y hy)]
    exact (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  · intro i
    unfold pd
    have hev : F t =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with w
          hw using h t ht w hw
    rw [hev.fderiv_eq, show (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) from rfl, fderiv_const_apply]
    rfl

/-- The time derivatives of the vorticity vanish outside the disc of radius `R₀ + 10⁻⁷ r₀`, and they
commute with `K` on the half-plane. -/
theorem forceRows_ring_succ_aux_dtjK (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) (Tst : ℝ)
    (Om : ℝ → R2 → ℝ) (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hz : ∀ t ∈ Ico 0 Tst, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ → Om t y = 0) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.dtj j Om z.1 z.2)
      (Ico 0 Tst ×ˢ univ) ∧
    (∀ t ∈ Ico 0 Tst, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
      SolutionConstruction.Designed.dtj j Om t y = 0) ∧
    ∀ t ∈ Ico 0 Tst, ∀ x ∈ Ring3D.halfPlane g.r₀, ∀ i : Fin 2,
      SolutionConstruction.Designed.dtj j (fun τ y ↦ K (Om τ) y i) t x =
        K (SolutionConstruction.Designed.dtj j Om t) x i := by
  induction j with
  | zero =>
    have e0 : ∀ F : ℝ → R2 → ℝ, SolutionConstruction.Designed.dtj 0 F = F := fun F ↦ by rfl
    refine ⟨by simpa only [e0] using hOm, by simpa only [e0] using hz,
        fun t _ x _ i ↦ by simp only [e0]⟩
  | succ j ih =>
    obtain ⟨hsm, hzj, hid⟩ := ih
    have e : ∀ F : ℝ → R2 → ℝ, SolutionConstruction.Designed.dtj (j + 1) F = fun t x ↦
        pdt (SolutionConstruction.Designed.dtj j F) t x := fun F ↦ by
      funext t x; exact forceRows_ring_succ_aux_dtj_succ j F t x
    have hflat := forceRows_ring_succ_aux_flat Tst _ (SolutionConstruction.Designed.dtj j Om) hzj
    have hsupp : ∀ t ∈ Ico 0 Tst, tsupport (SolutionConstruction.Designed.dtj j Om t) ⊆
        Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) :=
      fun t ht ↦ Evolution.tsupport_subset_of_vanish fun y hy ↦ hzj t ht y hy
    have hpar := hK.param Tst _ (forceRows_ring_succ_aux_R0lt g)
        (SolutionConstruction.Designed.dtj j Om) hsm hsupp
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact ReducedSystem.steer_timeRows_s_pot_9_aux_pdt Tst
          (SolutionConstruction.Designed.dtj j Om) hsm
    · intro t ht y hy; rw [e]; exact (hflat t ht y hy).1
    · intro t ht x hx i
      rw [forceRows_ring_succ_aux_dtj_succ]
      have hmem : Ico 0 Tst ∈ 𝓝[Ici 0] t :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun τ hτ ↦
          ⟨hτ.1, hτ.2⟩
      have hev :
          (fun τ ↦ SolutionConstruction.Designed.dtj j (fun τ y ↦ K (Om τ) y i) τ x) =ᶠ[𝓝[Ici 0] t]
          fun τ ↦ K (SolutionConstruction.Designed.dtj j Om τ) x i := by
        filter_upwards [hmem] with τ hτ using hid τ hτ x hx i
      unfold pdt
      rw [hev.derivWithin_eq (hid t ht x hx i)]
      have h2 := hpar.2 t ht x hx i
      unfold pdt at h2
      rw [h2, e]
      rfl

/-- The closed disc of radius `R₀ + 10⁻⁷ r₀` lies in the half-plane. -/
theorem forceRows_ring_succ_aux_ball_halfPlane (g : RingGeom) :
    Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) ⊆ Ring3D.halfPlane g.r₀ := by
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  have h1 : |y 1| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y 1
  have h2 := neg_abs_le (y 1)
  have h3 := g.R₀_le
  have h4 := g.r₀_pos
  change -g.r₀ < y 1
  linarith

/-- Iterated derivatives within `[0, τ]` and within `[0, τ']` agree on `[0, τ]` for `τ ≤ τ'`. -/
private theorem forceRows_ring_succ_aux_b_icc_mono {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    (f : ℝ → F') (τ τ' : ℝ)
    (hτ0 : 0 < τ) (hττ' : τ ≤ τ') (hf : ContDiffOn ℝ ∞ f (Icc 0 τ')) :
    ∀ (j : ℕ), ∀ t ∈ Icc 0 τ, iteratedDerivWithin j f (Icc 0 τ) t =
      iteratedDerivWithin j f (Icc 0 τ') t := by
  intro j
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hsub : Icc 0 τ ⊆ Icc 0 τ' := Icc_subset_Icc le_rfl hττ'
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        derivWithin_congr (fun s hs ↦ ih s hs) (ih t ht)]
    have hg : DifferentiableWithinAt ℝ (iteratedDerivWithin j f (Icc 0 τ')) (Icc 0 τ') t :=
      (hf.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast ENat.natCast_lt_top j)
        (uniqueDiffOn_Icc (by linarith))) t (hsub ht)
    exact (hg.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc hτ0 t ht)

/-- Iterated derivatives within `[0, τ]` and within `[0, ∞)` agree on `[0, τ]` for a function smooth
on a longer interval. -/
theorem forceRows_ring_succ_aux_b_icc_ici {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : ℝ → F') (τ T₂ : ℝ)
    (hτ0 : 0 < τ) (hτ : τ < T₂) (hf : ContDiffOn ℝ ∞ f (Icc 0 T₂)) (j : ℕ) (t : ℝ)
    (ht : t ∈ Icc 0 τ) :
    iteratedDerivWithin j f (Icc 0 τ) t = iteratedDerivWithin j f (Ici 0) t := by
  rw [forceRows_ring_succ_aux_b_icc_mono f τ T₂ hτ0 hτ.le hf j t ht]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Iio_mem_nhds (lt_of_le_of_lt ht.2 hτ)] with s hs
  show s ∈ Icc 0 T₂ ↔ s ∈ Ici 0
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt hs⟩⟩

/-- Division by the distance to the axis is bounded on `C^k` for functions supported in the disc of
radius `ρ < 3r₀/4`. -/
theorem forceSumRows_exist_s_tr_2_aux_quot (g' : RingGeom) (k : ℕ) {ρ : ℝ}
    (hρ : ρ < 3 * g'.r₀ / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : R2 → ℝ, ContDiff ℝ ∞ f → (∀ x : R2, ρ < ‖x‖ → f x = 0) →
      ContDiff ℝ ∞ (fun y ↦ f y / g'.rad y) ∧
      ∀ a : ℝ, 0 ≤ a → Analysis.cnorm k f ≤ ENNReal.ofReal a →
        Analysis.cnorm k (fun y ↦ f y / g'.rad y) ≤ ENNReal.ofReal (C * a) := by
  have hr := g'.r₀_pos
  have hm0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hmρ : ρ ≤ max ρ 0 := le_max_left _ _
  have hm3 : max ρ 0 < 3 * g'.r₀ / 4 := max_lt hρ (by positivity)
  have hO : IsOpen (Metric.ball (0 : R2) (3 * g'.r₀ / 4)) := Metric.isOpen_ball
  have hrad_pos : ∀ x ∈ Metric.ball (0 : R2) (3 * g'.r₀ / 4), 0 < g'.rad x := by
    intro x hx
    have hx1 : |x 1| ≤ ‖x‖ := by
      have h := PiLp.norm_apply_le x 1
      rwa [Real.norm_eq_abs] at h
    have hxn : ‖x‖ < 3 * g'.r₀ / 4 := by simpa using hx
    change 0 < Ring3D.rr g'.r₀ x
    unfold Ring3D.rr
    have h2 := neg_abs_le (x 1)
    linarith
  have hradC : ContDiff ℝ ∞ (fun x : R2 ↦ g'.rad x) := by
    change ContDiff ℝ ∞ (fun x : R2 ↦ Ring3D.rr g'.r₀ x)
    unfold Ring3D.rr
    exact contDiff_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff)
  have hfam : Evolution.SmoothFam (univ : Set Unit) (Metric.ball (0 : R2) (3 * g'.r₀ / 4))
      (fun _ x ↦ (1 : ℝ) / g'.rad x) :=
    Evolution.smoothFam_div hO (Evolution.smoothFam_const _ continuousOn_const)
      (Evolution.smoothFam_fixed _ _ hradC)
      (fun _ _ x hx ↦ (hrad_pos x hx).ne')
  have hcl : closure (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) ⊆
      Metric.ball (0 : R2) (3 * g'.r₀ / 4) := by
    rw [closure_ball (0 : R2) (by linarith : (max ρ 0 + 3 * g'.r₀ / 4) / 2 ≠ 0)]
    exact Metric.closedBall_subset_ball (by linarith)
  have hcpt : IsCompact (closure (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2))) := by
    rw [closure_ball (0 : R2) (by linarith : (max ρ 0 + 3 * g'.r₀ / 4) / 2 ≠ 0)]
    exact isCompact_closedBall _ _
  obtain ⟨b, hb0, hb⟩ := hfam.exists_cnormOn_le isCompact_univ hcpt hcl k
  have hbw : Analysis.cnormOn (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) k
      (fun x ↦ (1 : ℝ) / g'.rad x) ≤ ENNReal.ofReal b :=
    hb () (mem_univ _)
  refine ⟨2 ^ k * b, by positivity, fun f hf hvan ↦ ?_⟩
  have hO2 : IsOpen (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) := Metric.isOpen_ball
  have hsub2 : Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2) ⊆
      Metric.ball (0 : R2) (3 * g'.r₀ / 4) :=
    Metric.ball_subset_ball (by linarith)
  have hinvOn : ContDiffOn ℝ ∞ (fun x ↦ (1 : ℝ) / g'.rad x)
      (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) :=
    (hfam.smooth () (mem_univ _)).mono hsub2
  have hqOn : ContDiffOn ℝ ∞ (fun y ↦ f y / g'.rad y)
      (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) :=
    (hf.contDiffOn.mul hinvOn).congr fun y _ ↦ by ring
  have hvanq : ∀ x : R2, ρ < ‖x‖ → f x / g'.rad x = 0 := fun x hx ↦ by rw [hvan x hx, zero_div]
  have hts : tsupport (fun y ↦ f y / g'.rad y) ⊆
      Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2) :=
    (Evolution.tsupport_subset_of_vanish hvanq).trans (Metric.closedBall_subset_ball (by linarith))
  refine ⟨Evolution.contDiff_of_contDiffOn_of_tsupport hO2 hqOn hts, fun a ha haf ↦ ?_⟩
  have hfa : Analysis.cnormOn (Metric.ball (0 : R2) ((max ρ 0 + 3 * g'.r₀ / 4) / 2)) k f ≤
      ENNReal.ofReal a :=
    ((Analysis.cnormOn_mono_set (subset_univ _) k f).trans (Analysis.cnormOn_univ k f).le).trans haf
  have hmul := Evolution.cnormOn_mul_le hO2 hf.contDiffOn hinvOn ha hb0 hfa hbw
  rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish (show ρ <
      (max ρ 0 + 3 * g'.r₀ / 4) / 2 by linarith) hvanq k]
  have hcomm : ENNReal.ofReal (2 ^ k * a * b) = ENNReal.ofReal (2 ^ k * b * a) := by
    rw [mul_right_comm]
  refine le_trans (le_of_eq ?_) (hmul.trans (le_of_eq hcomm))
  congr 1; funext y; ring

/-- A function smooth near a disc in space and vanishing outside a smaller disc is smooth
everywhere. -/
theorem forceRows_ring_succ_aux_b_cover {J : Set ℝ} {F : ℝ → R2 → ℝ} {ρ R : ℝ} (hρR : ρ < R)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (J ×ˢ Metric.ball (0 : R2) R))
    (hvan : ∀ s ∈ J, ∀ y : R2, ρ < ‖y‖ → F s y = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (J ×ˢ univ) := by
  intro z hz
  by_cases hzR : ‖z.2‖ < R
  · have hmem : J ×ˢ Metric.ball (0 : R2) R ∈ nhdsWithin z (J ×ˢ univ) := by
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : R2) R) :=
        isOpen_univ.prod Metric.isOpen_ball
      have hzin : z ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : R2) R := ⟨mem_univ _, by simpa using hzR⟩
      filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hzin)] with w hw hw'
      exact ⟨hw.1, hw'.2⟩
    exact (hF z ⟨hz.1, by simpa using hzR⟩).mono_of_mem_nhdsWithin hmem
  · have hzρ : ρ < ‖z.2‖ := lt_of_lt_of_le hρR (not_lt.1 hzR)
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ {y : R2 | ρ < ‖y‖}) :=
      isOpen_univ.prod (isOpen_lt continuous_const continuous_norm)
    have hev : (fun z : ℝ × R2 ↦ F z.1 z.2) =ᶠ[nhdsWithin z (J ×ˢ univ)] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨mem_univ _, hzρ⟩)] with w hw hw'
      exact hvan w.1 hw.1 w.2 hw'.2
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev (hvan z.1 hz.1 z.2 hzρ)

/-- A time independent smooth function of finite `C^k` norms has uniform time rows. -/
theorem forceRows_ring_succ_aux_b_urConst (Tst : ℝ) (jm : ℕ) (G : R2 → ℝ) (hG : ContDiff ℝ ∞ G)
    (hfin : ∀ k : ℕ, Analysis.cnorm k G < ⊤) :
    ∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < Tst →
      Layer.EnvSmooth (Icc 0 τ₁) (fun _ y ↦ G y) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun _ : ℝ ↦ G x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k) := by
  refine ⟨fun _ k ↦ (Analysis.cnorm k G).toReal, fun _ _ ↦ ENNReal.toReal_nonneg, fun τ₁ _ _ ↦
      ⟨?_, fun i hi k τ _ ↦ ?_⟩⟩
  · exact hG.comp_contDiffOn contDiffOn_snd
  · rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      simp only [iteratedDerivWithin_zero]
      exact le_of_eq (ENNReal.ofReal_toReal (hfin k).ne).symm
    · have e : (fun x : R2 ↦ iteratedDerivWithin i (fun _ : ℝ ↦ G x) (Icc 0 τ₁) τ) = fun _ ↦ 0 := by
        funext x; rw [iteratedDerivWithin_const]; simp [h.ne']
      rw [e]
      exact (SolutionConstruction.designed_residual_rows_zero_aux_cnorm_zero k).trans
          (ENNReal.ofReal_le_ofReal ENNReal.toReal_nonneg)

/-- Uniform time rows pass from `F` to `F / r` when `F` vanishes outside the disc of radius
`ρ < r₀/2`. -/
theorem forceRows_ring_succ_aux_b_urDiv (g' : RingGeom) (T : Tower.TowerData g' κc Pr) (jm : ℕ)
    {ρ : ℝ} (hρ : ρ < g'.r₀ / 2)
    (F : ℝ → R2 → ℝ) (hvan : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, ρ < ‖y‖ → F τ y = 0)
    (hF : (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (F) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (F) s x) (Icc 0 τ₁) τ) ≤
          ENNReal.ofReal (A i k))) :
    (∃ A : ℕ → ℕ → ℝ, (∀ i k, 0 ≤ A i k) ∧ ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < T.pl.Tstar →
      Layer.EnvSmooth (Icc 0 τ₁) (fun τ y ↦ F τ y / g'.rad y) ∧ ∀ i ≤ jm, ∀ (k : ℕ), ∀ τ ∈ Icc 0 τ₁,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
          (fun τ y ↦ F τ y / g'.rad y) s x) (Icc 0 τ₁) τ) ≤ ENNReal.ofReal (A i k)) := by
  obtain ⟨A, hA0, hA⟩ := hF
  have hq := fun k ↦ forceSumRows_exist_s_tr_2_aux_quot g' k (hρ.trans (by linarith [g'.r₀_pos]))
  choose Cq hCq0 hCq using hq
  have hr := g'.r₀_pos
  refine ⟨fun i k ↦ Cq k * A i k, fun i k ↦ mul_nonneg (hCq0 k) (hA0 i k), fun τ₁ h0 h1 ↦
      ⟨?_, fun i hi k τ hτ ↦ ?_⟩⟩
  · have hρR : ρ < g'.r₀ / 2 := hρ
    refine forceRows_ring_succ_aux_b_cover (F := fun τ y ↦ F τ y / g'.rad y) (J := Icc 0 τ₁) hρR ?_
      (fun s hs y hy ↦ by
        show F s y / g'.rad y = 0; rw [hvan s ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩ y hy, zero_div])
    have hradC : ContDiff ℝ ∞ (fun x : R2 ↦ g'.rad x) := by
      change ContDiff ℝ ∞ (fun x : R2 ↦ Ring3D.rr g'.r₀ x)
      unfold Ring3D.rr
      exact contDiff_const.add ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff)
    have hrad_pos : ∀ x ∈ Metric.ball (0 : R2) (g'.r₀ / 2), 0 < g'.rad x := by
      intro x hx
      have hx1 : |x 1| ≤ ‖x‖ := by
        have h := PiLp.norm_apply_le x 1
        rwa [Real.norm_eq_abs] at h
      have hxn : ‖x‖ < g'.r₀ / 2 := by simpa using hx
      change 0 < Ring3D.rr g'.r₀ x
      unfold Ring3D.rr
      have h2 := neg_abs_le (x 1)
      linarith
    have hF1 := (hA τ₁ h0 h1).1
    have hnum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2)
        (Icc 0 τ₁ ×ˢ Metric.ball (0 : R2) (g'.r₀ / 2)) :=
      hF1.mono (prod_mono subset_rfl (subset_univ _))
    have hden : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g'.rad z.2)
        (Icc 0 τ₁ ×ˢ Metric.ball (0 : R2) (g'.r₀ / 2)) :=
      hradC.comp_contDiffOn contDiffOn_snd
    exact hnum.div hden fun z hz ↦ (hrad_pos z.2 hz.2).ne'
  · have hT₂ : τ₁ < (τ₁ + T.pl.Tstar) / 2 := by linarith
    have hT₂' : (τ₁ + T.pl.Tstar) / 2 < T.pl.Tstar := by linarith
    have hτT : τ ∈ Ico 0 T.pl.Tstar := ⟨hτ.1, lt_of_le_of_lt hτ.2 h1⟩
    obtain ⟨hsm, hbd⟩ := SolutionConstruction.designed_residual_rows_aux_ur_dtj T.pl.Tstar jm F
        A hA τ hτT i hi
    have hslice : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ F s x)
        (Icc 0 ((τ₁ + T.pl.Tstar) / 2)) := fun x ↦
      (hA _ (h0.trans hT₂) hT₂').1.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦
        ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x / g'.rad x) (Icc 0 τ₁) τ) =
        fun x ↦ SolutionConstruction.Designed.dtj i F τ x / g'.rad x := by
      funext x
      have e1 : (fun s ↦ F s x / g'.rad x) = (g'.rad x)⁻¹ • fun s ↦ F s x := by
        funext s; simp [div_eq_inv_mul]
      rw [e1, iteratedDerivWithin_const_smul_field, SolutionConstruction.Designed.dtj,
        forceRows_ring_succ_aux_b_icc_ici _ τ₁ _ h0 hT₂ (hslice x) i τ hτ, smul_eq_mul,
          inv_mul_eq_div]
    rw [e]
    have hv : ∀ y : R2, ρ < ‖y‖ → SolutionConstruction.Designed.dtj i F τ y = 0 := by
      intro y hy
      simp only [SolutionConstruction.Designed.dtj]
      have hmem : Ico 0 T.pl.Tstar ∈ 𝓝[Ici 0] τ :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hτT.2)) fun s hs ↦
          ⟨hs.1, hs.2⟩
      rw [Filter.EventuallyEq.iteratedDerivWithin_eq (f := fun s ↦ F s y) (g := fun _ ↦ (0 : ℝ))
        (by filter_upwards [hmem] with s hs; exact hvan s hs y hy) (hvan τ hτT y hy)]
      simp
    exact (hCq k _ hsm hv).2 (A i k) (hA0 i k) (hbd k)

/-- The designed layers `omL m` and `GamL m`, `m ≥ 1`, vanish outside the disc of radius `R₀`. -/
private theorem forceRows_ring_succ_aux_layer_vanish (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m)
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) (y : R2) (hy : g.R₀ < ‖y‖) :
    Designed.omL T m t y = 0 ∧ Designed.GamL T m t y = 0 := by
  by_cases htin : T.pl.tIn m ≤ t
  swap
  · simp [Designed.omL, Designed.GamL, htin]
  obtain ⟨n, _, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  have hmn : m ≤ n + 1 := by
    by_contra h
    push Not at h
    have hmono : T.pl.t (n + 1) ≤ T.pl.tIn m := by
      change T.pl.t (n + 1) ≤ T.pl.t (m - 1)
      exact (hT.state (m - 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
    linarith
  have hI : T.pl.t (n + 1) ∈ T.pl.I (n + 1) :=
    ⟨le_rfl, (hT.state (n + 2) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)⟩
  obtain ⟨-, -, hpde, -, hsz⟩ := hT.older (n + 1) (by omega) (T.pl.t (n + 1)) hI m hm hmn
  have hmem : t ∈ Icc (T.pl.tIn m) (T.pl.t (n + 1)) := ⟨htin, hnlt.le⟩
  obtain ⟨R', -, -, Kc', hH, -, -⟩ := hpde
  have hnode : ‖T.node m t‖ ≤ g.R₀ / 2 := by
    have h := hH.wf.node_ok t hmem
    have hxc : (T.nbg m (T.pl.t (n + 1))).xc t = T.node m t := by
      simp [Tower.TowerData.nbg, min_eq_left hmem.2, max_eq_left hmem.1]
    rwa [hxc] at h
  have hℓ : (T.pl.P m).gammaStar * (T.pl.P m).ell ≤ g.R₀ / 2 :=
    (hH.phase t hmem).ℓ'_le.trans
      (by unfold Layer.ell0Ring; exact (min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨R, -, tv, hout, -, -, hθ, hω, -, -⟩ := hsz
  have hfar : ∀ S : Set R2, S ⊆
      Metric.closedBall (0 : R2) ((T.pl.P m).gammaStar * (T.pl.P m).ell) ∪ tsupport χ₀ →
      y - T.xc t - T.nodeRel m t ∉ S := by
    intro S hS hyS
    have hnode' : y - T.xc t - T.nodeRel m t = y - T.node m t := by
      simp only [Tower.TowerData.nodeRel]; abel
    rw [hnode'] at hyS
    have hdist : g.R₀ / 2 < ‖y - T.node m t‖ := by
      have := norm_sub_norm_le y (T.node m t)
      linarith
    rcases hS hyS with h1 | h2
    · rw [mem_closedBall_zero_iff] at h1; linarith
    · have h3 := hχ.supp h2
      rw [Metric.mem_ball, dist_zero_right] at h3; linarith
  refine ⟨?_, ?_⟩
  · simp only [Designed.omL, ite_eq_left htin, hω t hmem]
    exact image_eq_zero_of_notMem_tsupport (hfar _ (hout.supp_om t hmem))
  · simp only [Designed.GamL, ite_eq_left htin, hθ t hmem]
    exact image_eq_zero_of_notMem_tsupport (hfar _ ((hout.supp_gam t hmem).trans subset_union_left))

/-- The designed base layer vanishes outside the disc of radius `R₀`. -/
private theorem forceRows_ring_succ_aux_base_vanish {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b)
    (ht0 : T.pl.t 0 = 0) (t : ℝ) (ht : 0 ≤ t) (y : R2) (hy : g.R₀ < ‖y‖) :
    Designed.omL T 0 t y = 0 ∧ Designed.GamL T 0 t y = 0 := by
  have htin : T.pl.tIn 0 ≤ t := by change T.pl.t (0 - 1) ≤ t; simp [ht0, ht]
  have hℓ := b.ell0_pos
  have hℓR : b.ell0 < ‖y‖ := by linarith [b.ell0_le, g.R₀_pos]
  obtain ⟨hθ, -, hω⟩ := hB.layer0 t ht
  have hopen : IsOpen {z : R2 | b.ell0 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  set Ψ0 : R2 → ℝ := fun z ↦ T.pl.Om0 t / T.pl.base.N0 ^ 2 * g.r₀ *
      Real.cos (T.pl.base.N0 * (inner ℝ (T.pl.xiN 0 t) (z - T.xc t) + T.basePhaseOff t)) *
        Pr.f (b.ell0⁻¹ • z) with hΨ0
  have hΨev : Ψ0 =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [hopen.mem_nhds hℓR] with z hz
    simp only [hΨ0, timeReg_zero_base_ring_s_pot_3_aux_fzero _ b.ell0 hℓ z hz, mul_zero]
  have hpd : ∀ (G : R2 → ℝ), G =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) →
      ∀ j : Fin 2, pd j G =ᶠ[𝓝 y] fun _ ↦ 0 := by
    intro G hG j
    have hev : ∀ᶠ z in 𝓝 y, G =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) := hG.eventually_nhds
    filter_upwards [hev] with z hz
    change fderiv ℝ G z (e j) = 0
    rw [Filter.EventuallyEq.fderiv_eq hz]
    simp
  have hpd0 : ∀ (G : R2 → ℝ), G =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) → ∀ j : Fin 2, pd j G y = 0 :=
    fun G hG j ↦ (hpd G hG j).self_of_nhds
  refine ⟨?_, ?_⟩
  · have h := hω y
    simp only [Designed.omL, ite_eq_left htin]
    rw [h]
    change -(g.rad y)⁻¹ * Ring3D.Lop g.r₀ Ψ0 y = 0
    unfold Ring3D.Lop
    rw [hpd0 _ (hpd Ψ0 hΨev 1) 1, hpd0 _ hΨev 1, hpd0 _ (hpd Ψ0 hΨev 0) 0]
    ring
  · have h := hθ y
    simp only [Designed.GamL, ite_eq_left htin]
    rw [h]
    change T.pl.base.Theta0 * Real.sin _ * Pr.f (b.ell0⁻¹ • y) = 0
    rw [timeReg_zero_base_ring_s_pot_3_aux_fzero _ b.ell0 hℓ y hℓR, mul_zero]

/-- The steering vorticity vanishes outside the disc of radius `R₀ + 10⁻⁷ r₀`. -/
private theorem forceRows_ring_succ_aux_steer_vanish (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) (y : R2) (hy : g.R₀ + 1e-7 * g.r₀ < ‖y‖) :
      T.omSt t y = 0 := by
  obtain ⟨n, _, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  obtain ⟨h12, hrun⟩ := hT.run (n + 1) (by omega)
  have hs : T.SteerAlongRun η (T.pl.t (n + 1 + 1)) := hrun.steering
  obtain ⟨-, hs2⟩ := hs
  have hmono : T.pl.t (n + 1) ≤ T.pl.t (n + 1 + 1) :=
    (hT.state (n + 2) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
  obtain ⟨-, -, hsupp⟩ := hs2 t ⟨ht.1, hnlt.le.trans hmono⟩
  have hxc := (node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT).2 t ht
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  have h1 := hsupp hmem
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  have h2 : ‖y‖ ≤ ‖y - T.xc t‖ + ‖T.xc t‖ := by
    calc ‖y‖ = ‖(y - T.xc t) + T.xc t‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith [hxc.1]

/-- The background swirl `GamBar` is supported in the torus. -/
theorem forceRows_ring_succ_aux_gamBar_supp {Cn : ℝ → ℝ} (T : Tower.TowerData g κc Pr)
    (hB : T.BaseOKRing Cn b) :
    tsupport T.GamBar ⊆ g.torus := by
  change tsupport T.GamBar ⊆ Metric.closedBall 0 g.R₀
  rw [hB.GamBar_eq]
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  exact hx (by change b.Gbar0 * b.η ‖x‖ = 0; rw [b.η_zero _ h.le, mul_zero])

/-- All designed fields, the steering vorticity and the background swirl vanish outside the disc of
radius `R₀ + 10⁻⁷ r₀`. -/
theorem forceRows_ring_succ_aux_vanish (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
      T.omSt t y = 0 ∧ T.GamBar y = 0 ∧
      (∀ m, Designed.omL T m t y = 0 ∧ Designed.GamL T m t y = 0) ∧
      Designed.om T t y = 0 ∧ Designed.Gam T t y = 0 := by
  intro t ht y hy
  have hr := g.r₀_pos
  have hyR : g.R₀ < ‖y‖ := by linarith
  have ht0 : T.pl.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hst := forceRows_ring_succ_aux_steer_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring
      hCg T hT t ht y hy
  have hGB : T.GamBar y = 0 := by
    have hsub := forceRows_ring_succ_aux_gamBar_supp T hT.base
    exact image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hsub h
      simp only [RingGeom.torus, Metric.mem_closedBall, dist_zero_right] at this
      linarith
  have hlay : ∀ m, Designed.omL T m t y = 0 ∧ Designed.GamL T m t y = 0 := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0; exact forceRows_ring_succ_aux_base_vanish T hT.base ht0 t ht.1 y hyR
    · exact forceRows_ring_succ_aux_layer_vanish NStar Cr Cg K hK χ₀ hχ η T hT m hm t ht y hyR
  refine ⟨hst, hGB, hlay, ?_, ?_⟩
  · simp only [Designed.om, hst, fun m ↦ (hlay m).1, tsum_zero, add_zero]
  · simp only [Designed.Gam, hGB, fun m ↦ (hlay m).2, tsum_zero, add_zero]

/-- Joint smoothness on `[0, τ'] × ℝ²` for every `0 < τ' < T*` gives it for every `τ < T*`: a
nonpositive `τ` gives a subset of `[0, T*/2] × ℝ²`, or the empty set when `T* ≤ 0`. -/
private theorem contDiffOn_Icc_zero_of_pos {F : ℝ × R2 → ℝ} {Tstar τ : ℝ} (hτ : τ < Tstar)
    (h : ∀ τ', 0 < τ' → τ' < Tstar → ContDiffOn ℝ ∞ F (Icc 0 τ' ×ˢ univ)) :
    ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ univ) := by
  rcases lt_or_ge 0 τ with h0 | h0
  · exact h τ h0 hτ
  rcases lt_or_ge 0 Tstar with hS | hS
  · exact (h (Tstar / 2) (by linarith) (by linarith)).mono
      (prod_mono (Icc_subset_Icc_right (by linarith)) le_rfl)
  · rw [Icc_eq_empty (by linarith), empty_prod]
    exact contDiffOn_empty

/-- The layer swirl and vorticity, switched on at the birth time, are jointly smooth on `[0, τ]`. -/
theorem forceRows_ring_succ_aux_siteSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (τ : ℝ)
    (hτ : τ < T.pl.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then T.pl.θL m z.1 z.2 else 0)
      (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then T.pl.omL m z.1 z.2 else 0)
      (Icc 0 τ ×ˢ univ) := by
  suffices key : ∀ τ' : ℝ, 0 < τ' → τ' < T.pl.Tstar →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then T.pl.θL m z.1 z.2 else 0)
      (Icc 0 τ' ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn m ≤ z.1 then T.pl.omL m z.1 z.2 else 0)
      (Icc 0 τ' ×ˢ univ) by
    exact ⟨contDiffOn_Icc_zero_of_pos hτ fun τ' h0 h1 ↦ (key τ' h0 h1).1,
      contDiffOn_Icc_zero_of_pos hτ fun τ' h0 h1 ↦ (key τ' h0 h1).2⟩
  intro τ hτ0 hτ
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hCg := hΘ.cg
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    have ht0 : T.pl.tIn 0 = 0 := by
      change T.pl.t (0 - 1) = 0
      exact ((hT.state 1 le_rfl).1).t_zero
    obtain ⟨hθ, hω, -⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT τ hτ0 hτ
    refine ⟨hθ.congr ?_, hω.congr ?_⟩ <;>
    · rintro ⟨s, y⟩ ⟨hs, -⟩
      simp only [ht0, ite_eq_left (show (0 : ℝ) ≤ s from hs.1)]
  · obtain ⟨k₂, _, hk₂⟩ := forceRows_ring_succ_aux_stage NStar Cr Cg T hT τ hτ
    have h := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η hΘ.cutR T hT hΘ
      m hm (max k₂ (max m 2)) (le_max_of_le_right (le_max_right _ _))
        (le_max_of_le_right (le_max_left _ _))
    have hsm : StrictMono T.pl.t := fun a c hac ↦
      ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega)
        (show c ≤ c + 1 by omega) hac
    have hsub : Icc 0 τ ×ˢ (univ : Set R2) ⊆ Iic (T.pl.t (max k₂ (max m 2))) ×ˢ univ :=
      prod_mono (fun s hs ↦ (hs.2.trans (hk₂.le.trans (hsm.monotone (le_max_left _ _))))) subset_rfl
    exact ⟨h.1.mono hsub, h.2.1.mono hsub⟩

/-- The designed layers `GamL m` and `omL m` are jointly smooth on `[0, τ]`. -/
theorem forceRows_ring_succ_aux_fixedSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) (τ : ℝ)
    (hτ : τ < T.pl.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.GamL T m z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.omL T m z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  obtain ⟨thr4, Kc, _, _⟩ := hΘ.nring
  obtain ⟨hθ, hω⟩ := forceRows_ring_succ_aux_siteSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ hτ
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 τ) := hΘ.xc.mono fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτ⟩
  have hsh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, z.2 - T.xc z.1)) (Icc 0 τ ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
  have hmaps : Set.MapsTo (fun z : ℝ × R2 ↦ (z.1, z.2 - T.xc z.1)) (Icc 0 τ ×ˢ univ)
      (Icc 0 τ ×ˢ univ) :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  refine ⟨(hθ.comp hsh hmaps).congr fun z _ ↦ ?_, (hω.comp hsh hmaps).congr fun z _ ↦ ?_⟩
  · unfold Designed.GamL; rfl
  · unfold Designed.omL; rfl

/-- The designed layer is supported in the disc of radius `R₀ + 10⁻⁷ r₀`, its velocity is `K`
applied to its vorticity and is jointly smooth on the half-plane. -/
theorem forceRows_ring_succ_aux_layerK (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.omL T m z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.GamL T m z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, tsupport (Designed.omL T m t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.GamL T m t) ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀)) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, ∀ x ∈ Ring3D.halfPlane g.r₀, Designed.vL T m t x =
      K (Designed.omL T m t) x) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.vL T m z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ Ring3D.halfPlane g.r₀) := by
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hCg := hΘ.cg
  have hvan := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  have hom : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.omL T m z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ univ) :=
    forceRows_ring_succ_aux_localH T.pl.Tstar univ _ fun τ hτ0 hτ ↦
      (forceRows_ring_succ_aux_fixedSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ hτ).2
  have hga : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.GamL T m z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ univ) :=
    forceRows_ring_succ_aux_localH T.pl.Tstar univ _ fun τ hτ0 hτ ↦
      (forceRows_ring_succ_aux_fixedSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ m τ hτ).1
  have hsupp : ∀ t ∈ Ico 0 T.pl.Tstar, tsupport (Designed.omL T m t) ⊆
      Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.GamL T m t) ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) := fun t ht ↦
    ⟨Evolution.tsupport_subset_of_vanish fun y hy ↦ ((hvan t ht y hy).2.2.1 m).1,
     Evolution.tsupport_subset_of_vanish fun y hy ↦ ((hvan t ht y hy).2.2.1 m).2⟩
  have hid : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ x ∈ Ring3D.halfPlane g.r₀, Designed.vL T m t x =
      K (Designed.omL T m t) x := by
    intro t ht x hx
    by_cases hin : T.pl.tIn m ≤ t
    · have e1 : Designed.omL T m t = fun y' ↦ T.pl.omL m t (y' - T.xc t) := by
        funext y'; unfold Designed.omL; rw [ite_eq_left hin]
      unfold Designed.vL
      rw [ite_eq_left hin, e1]
      exact hT.usesK.1 m t ht hin x hx
    · have e1 : Designed.omL T m t = fun _ ↦ (0 : ℝ) := by
        funext y'; unfold Designed.omL; rw [ite_eq_right hin]
      unfold Designed.vL
      rw [ite_eq_right hin, e1, forceRows_ring_succ_aux_K0 K hK]; rfl
  refine ⟨hom, hga, hsupp, hid, ?_⟩
  exact (forceRows_ring_succ_aux_Ksmooth K hK T.pl.Tstar _ hom fun t ht ↦ (hsupp t ht).1).congr
    fun z hz ↦ hid z.1 hz.1 z.2 hz.2

/-- The steering velocity and vorticity are jointly smooth on `[0, τ]`. -/
theorem forceRows_ring_succ_aux_b_p_steerJoint (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (τ : ℝ) (hτ : τ < T.pl.Tstar) :
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 i) (Icc 0 τ ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 τ ×ˢ univ) := by
  suffices key : ∀ τ' : ℝ, 0 < τ' → τ' < T.pl.Tstar →
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 i) (Icc 0 τ' ×ˢ univ)) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 τ' ×ˢ univ) by
    exact ⟨fun i ↦ contDiffOn_Icc_zero_of_pos hτ fun τ' h0 h1 ↦ (key τ' h0 h1).1 i,
      contDiffOn_Icc_zero_of_pos hτ fun τ' h0 h1 ↦ (key τ' h0 h1).2⟩
  intro τ hτ0 hτ
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  have hCg := hΘ.cg
  have hnear := node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT
  set T₂ : ℝ := (τ + T.pl.Tstar) / 2 with hT₂
  have hτT₂ : τ < T₂ := by rw [hT₂]; linarith
  have hT₂T : T₂ < T.pl.Tstar := by rw [hT₂]; linarith
  have hT₂0 : 0 < T₂ := hτ0.trans hτT₂
  obtain ⟨n, hn1, hnlt⟩ := forceRows_ring_succ_aux_stage NStar Cr Cg T hT T₂ hT₂T
  obtain ⟨hDsel, hrun⟩ := hT.run n hn1
  have hs : T.SteerAlongRun η (T.pl.t (n + 1)) := hrun.steering
  obtain ⟨hη, hsA⟩ := hs
  have hsm : StrictMono T.pl.t := fun a c hac ↦
    ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have htn : T₂ ≤ T.pl.t (n + 1) := hnlt.le.trans (hsm.monotone (Nat.le_succ n))
  obtain ⟨Hs, Hc, Hz0⟩ := ReducedSystem.steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpdH, hq⟩ := ReducedSystem.pd_perpGrad_contDiff_compact
      (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j ↦ (hpdH j).2.2
  obtain ⟨Φ, hΦs, -, hΦ⟩ := ReducedSystem.exists_smooth_inv_rad g
  obtain ⟨hψ', hder⟩ := fanBridge_bg_coeff_smooth_s_cyl_8_aux_steer NStar Cr Cg K hK χ₀ hχ η T
      hT T₂ hT₂0 hT₂T
  have hxcN : ∀ t ∈ Ico 0 T₂, ‖T.xc t‖ ≤ g.r₀ / 2 := by
    intro t ht
    have hbound := (hnear.2 t ⟨ht.1, ht.2.trans hT₂T⟩).1
    linarith only [hbound, g.r₀_pos]
  set S : Set (ℝ × R2) := Ico 0 T₂ ×ˢ (univ : Set R2)
  have hmaps : Set.MapsTo (fun z : ℝ × R2 ↦ z.1) S (Icc 0 T₂) := fun z hz ↦ ⟨hz.1.1, hz.1.2.le⟩
  have hxc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.xc z.1) S :=
    (hΘ.xc.mono
      (fun s hs ↦ ⟨And.left hs, lt_of_le_of_lt (And.right hs) hT₂T⟩)).comp contDiffOn_fst hmaps
  have hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (ReducedSystem.vSt g η T.xc T.pl.ψ z.1 z.2) i) S := by
    intro i
    have hrep : ∀ z ∈ S, (ReducedSystem.vSt g η T.xc T.pl.ψ z.1 z.2) i =
        (derivWithin T.pl.ψ (Icc 0 T₂) z.1 * (g.r₀ + (T.xc z.1) 1) * Φ z.2) *
          (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - T.xc z.1)) i := by
      intro z hz
      have h := ReducedSystem.vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ T.xc T.pl.ψ z.1
          (hxcN z.1 hz.1) z.2
      rw [h, PiLp.smul_apply, smul_eq_mul, hder z.1 hz.1]
      rfl
    refine ContDiffOn.congr ?_ hrep
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin T.pl.ψ (Icc 0 T₂) z.1) S :=
      hψ'.comp contDiffOn_fst hmaps
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + (T.xc z.1) 1) S :=
      contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxc)
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.2) S := hΦs.comp_contDiffOn contDiffOn_snd
    have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - T.xc z.1)) i) S :=
      (hq i).1.comp_contDiffOn (contDiffOn_snd.sub hxc)
    exact ((h1.mul h2).mul h3).mul h4
  have hω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ReducedSystem.omSt g η T.xc T.pl.ψ z.1 z.2) S := by
    have h0 := ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z : ℝ × R2 ↦
        (ReducedSystem.vSt g η T.xc T.pl.ψ z.1 z.2) 1) (hv 1) 0
    have h1 := ReducedSystem.steer_timeRows_s_pot_9_aux_pd (fun z : ℝ × R2 ↦
        (ReducedSystem.vSt g η T.xc T.pl.ψ z.1 z.2) 0) (hv 0) 1
    exact (h0.sub h1).congr fun z _ ↦ rfl
  have hsubS : Icc (0 : ℝ) τ ×ˢ (univ : Set R2) ⊆ S :=
    prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτT₂⟩) subset_rfl
  refine ⟨fun i ↦ ((hv i).mono hsubS).congr ?_, (hω.mono hsubS).congr ?_⟩
  · rintro ⟨s, y⟩ ⟨hs, -⟩
    change T.vSt s y i = ReducedSystem.vSt g η T.xc T.pl.ψ s y i
    rw [(hsA s ⟨hs.1, hs.2.trans (hτT₂.le.trans htn)⟩).1]
  · rintro ⟨s, y⟩ ⟨hs, -⟩
    change T.omSt s y = ReducedSystem.omSt g η T.xc T.pl.ψ s y
    rw [(hsA s ⟨hs.1, hs.2.trans (hτT₂.le.trans htn)⟩).2.1]
    rfl

end SolutionConstruction
end Ring
end EulerBlowup
