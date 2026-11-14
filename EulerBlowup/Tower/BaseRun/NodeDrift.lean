/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Tower.BaseRun.NodeDrift.Bounds

/-!
# Numerical budgets for the drift of the centre and the nodes

Numerical lemmas check that the drifts of the centre and the nodes fit inside the confinement radii
once `log N₁ ≥ 1e5`, as `base_alongRun_ring` needs: the stretching, buoyancy and phase budgets, the
node velocity budget `U`, and the bounds that put the base budgets into the additive box
(`base_alongRun_ring_s_tr_5_aux_num_n7`) and close the confinement of the centre and node 1
(`base_alongRun_ring_s_tr_5_aux_num_n15`). The gradient error at node 1 is bounded by
`base_alongRun_ring_s_unq_3_aux_epsDΩ`. The drift bounds are in
`EulerBlowup.Tower.BaseRun.NodeDrift.Bounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Numerical bound `a_F ≤ N^(1-β) ρ` for the base confinement. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n4 (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hQ1 : 0 ≤ Csh * Real.log N ^ Csh) (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hcensus : (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) ^ 2 * Gg ^ 2 *
      (1 + (Lf + 4 / ψ₀)) ^ 4 * (1 + 5 / ψ₀) ^ 2 * Real.log N ^ 2 ≤ Gd / 2)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) : aF ≤ N ^ (1 - β) * ρ := by
  obtain ⟨hNp, hρ0, hL5, _, hT10, hT1L, hN0sq, _, _, hρ94, _, _, _, _, _, _, hρn0, _, hσ316, _,
      hN0L, hA0L, hr0L, hriL, hkrL, hliL, hσL, hCl0, hρn64, _, _, hTh5, hTh402, _, _⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, _, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1 with hQdef
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hL0 : 0 ≤ L := by linarith
  have hGg0 : 0 < Gg := by linarith
  have hσ0 : 0 < σ₀ := by linarith
  have hψinv : 0 < ψ₀⁻¹ := inv_pos.2 hψ0
  have hQ1' : 1 ≤ Q := by rw [hQdef]; linarith
  have hClQ : Cl ≤ Q := by rw [hCldef, hQdef]; linarith
  have hTh1 : 1 ≤ 1 + Th := by linarith
  have hT1σ : T1 * σ₀ = Th := by rw [hT1]; exact div_mul_cancel₀ _ (ne_of_gt hσ0)
  have hψ5 : 1 ≤ 1 + 5 / ψ₀ := by grind
  have hψ5' : ψ₀⁻¹ ≤ 1 + 5 / ψ₀ := by rw [div_eq_mul_inv]; linarith
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have haF' : aF = 16 * N * T1 * ψ₀⁻¹ * Cl * Gg * N ^ (-2 + (1/80 : ℝ)) + 128 * N * T1 * ψ₀⁻¹ * Gg ^
      3 * ρn ^ 2 := by
    grind
  have hNsplit : N * N ^ (-2 + (1/80 : ℝ)) = N ^ (1 - (1/80 : ℝ)) * N ^ (-2 + 2 * (1/80 : ℝ)) := by
    rw [← Real.rpow_add hN, show (1 - (1/80 : ℝ)) + (-2 + 2 * (1/80 : ℝ)) =
        1 + (-2 + (1/80 : ℝ)) by norm_num,
      Real.rpow_add hN (1 : ℝ) (-2 + (1/80 : ℝ)), Real.rpow_one]
  have hP : (1 + Th) * (1 + 5 / ψ₀) * Q * Gg ≤ Gd / 2 := by
    have a1 : (1 : ℝ) ≤ Q * Gg := one_le_mul_of_one_le_of_one_le hQ1' hGg
    have a2 : (1 : ℝ) ≤ (1 + Th) ^ 3 := one_le_pow₀ hTh1
    have a3 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have h2nd : (1 : ℝ) ≤ Q * Gg * (1 + Th) ^ 3 * (1 + 5 / ψ₀) * L ^ 2 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) hψ5) a3
    have hP0 : 0 ≤ (1 + Th) * (1 + 5 / ψ₀) * Q * Gg := by positivity
    calc (1 + Th) * (1 + 5 / ψ₀) * Q * Gg =
          ((1 + Th) * (1 + 5 / ψ₀) * Q * Gg) * 1 := (mul_one _).symm
      _ ≤ ((1 + Th) * (1 + 5 / ψ₀) * Q * Gg) * (Q * Gg * (1 + Th) ^ 3 * (1 + 5 / ψ₀) * L ^ 2) :=
          mul_le_mul_of_nonneg_left h2nd hP0
      _ = Q ^ 2 * Gg ^ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2 := by ring
      _ ≤ Gd / 2 := hcensus
  have hA : 16 * N * T1 * ψ₀⁻¹ * Cl * Gg * N ^ (-2 + (1/80 : ℝ)) ≤
      (1/2) * (N ^ (1 - (1/80 : ℝ)) * ρ) := by
    have h32 : 32 * T1 ≤ 1 + Th := by
      have := mul_le_mul_of_nonneg_left (show (32 : ℝ) ≤ σ₀ by linarith) hT10.le
      rw [hT1σ] at this
      linarith
    have h1 : 32 * T1 * ψ₀⁻¹ ≤ (1 + Th) * (1 + 5 / ψ₀) :=
      calc 32 * T1 * ψ₀⁻¹ = (32 * T1) * ψ₀⁻¹ := by ring
        _ ≤ (1 + Th) * (1 + 5 / ψ₀) := mul_le_mul h32 hψ5' hψinv.le (by positivity)
    have h2 : 32 * T1 * ψ₀⁻¹ * Cl * Gg ≤ Gd / 2 :=
      calc 32 * T1 * ψ₀⁻¹ * Cl * Gg ≤ (1 + Th) * (1 + 5 / ψ₀) * Q * Gg := by
            apply mul_le_mul _ le_rfl hGg0.le (by positivity)
            exact mul_le_mul h1 hClQ hCl0 (by positivity)
        _ ≤ Gd / 2 := hP
    calc 16 * N * T1 * ψ₀⁻¹ * Cl * Gg * N ^ (-2 + (1/80 : ℝ))
        = (1/2) * (32 * T1 * ψ₀⁻¹ * Cl * Gg) * (N * N ^ (-2 + (1/80 : ℝ))) := by ring
      _ ≤ (1/2) * (Gd / 2) * (N * N ^ (-2 + (1/80 : ℝ))) := by gcongr
      _ ≤ (1/2) * Gd * (N * N ^ (-2 + (1/80 : ℝ))) := by gcongr; linarith
      _ = (1/2) * (N ^ (1 - (1/80 : ℝ)) * ρ) := by rw [hNsplit, hρ]; ring
  have hB : 128 * N * T1 * ψ₀⁻¹ * Gg ^ 3 * ρn ^ 2 ≤ (1/2) * (N ^ (1 - (1/80 : ℝ)) * ρ) := by
    have hρn2 : ρn ^ 2 ≤ (ρ / 64) ^ 2 := pow_le_pow_left₀ hρn0 hρn64 2
    have hGN : Gg ≤ N ^ ((1/80 : ℝ) / 4) := hGgv.trans (hGvd.trans hSLd)
    have hG3 : Gg ^ 3 ≤ N ^ ((1/80 : ℝ) / 4 * 3) :=
      calc Gg ^ 3 ≤ (N ^ ((1/80 : ℝ) / 4)) ^ 3 := pow_le_pow_left₀ hGg0.le hGN 3
        _ = N ^ ((1/80 : ℝ) / 4 * 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
    have hsmall : T1 * ψ₀⁻¹ * N ^ (-2 + 4 * (1/80 : ℝ)) ≤ 1 := by
      have h1 : T1 * ψ₀⁻¹ ≤ L ^ 20 * 1e30 := by
        have e1 : T1 * ψ₀⁻¹ ≤ L * L := mul_le_mul hT1L hψL hψinv.le hL0
        have e2 : L * L ≤ L ^ 20 := by rw [← pow_two]; exact hLk 2 (by norm_num)
        linarith
      calc T1 * ψ₀⁻¹ * N ^ (-2 + 4 * (1/80 : ℝ)) ≤ (L ^ 20 * 1e30) * N ^ (-2 + 4 * (1/80 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN.le _)
        _ = N ^ (-2 + 4 * (1/80 : ℝ)) * (L ^ 20 * 1e30) := mul_comm _ _
        _ ≤ 1 := hM2 _ (by norm_num)
    have eL : N ^ ((1 : ℝ) + (1/80 : ℝ) / 4 * 3 + (-2 + 9 / 4 * (1/80 : ℝ))) =
        N * N ^ ((1/80 : ℝ) / 4 * 3) * N ^ (-2 + 9 / 4 * (1/80 : ℝ)) := by
      rw [Real.rpow_add hN ((1 : ℝ) + (1/80 : ℝ) / 4 * 3) (-2 + 9 / 4 * (1/80 : ℝ)),
          Real.rpow_add hN (1 : ℝ) ((1/80 : ℝ) / 4 * 3), Real.rpow_one]
    have eR : N ^ ((1 - (1/80 : ℝ)) + (-2 + 4 * (1/80 : ℝ))) =
        N ^ (1 - (1/80 : ℝ)) * N ^ (-2 + 4 * (1/80 : ℝ)) := Real.rpow_add hN _ _
    have hexp3 : N * N ^ ((1/80 : ℝ) / 4 * 3) * N ^ (-2 + 9 / 4 * (1/80 : ℝ)) =
        N ^ (1 - (1/80 : ℝ)) * N ^ (-2 + 4 * (1/80 : ℝ)) := by
      rw [← eL, ← eR]; norm_num
    have hρX0 : 0 ≤ ρ * N ^ (1 - (1/80 : ℝ)) := mul_nonneg hρ0.le (Real.rpow_nonneg hN.le _)
    calc 128 * N * T1 * ψ₀⁻¹ * Gg ^ 3 * ρn ^ 2
        ≤ 128 * N * T1 * ψ₀⁻¹ * N ^ ((1/80 : ℝ) / 4 * 3) * (ρ / 64) ^ 2 := by
          gcongr 128 * N * T1 * ψ₀⁻¹ * ?_ * ?_
      _ = (1/32) * (T1 * ψ₀⁻¹) * ρ * (N * N ^ ((1/80 : ℝ) / 4 * 3) * ρ) := by ring
      _ ≤ (1/32) * (T1 * ψ₀⁻¹) * ρ *
          (N * N ^ ((1/80 : ℝ) / 4 * 3) * N ^ (-2 + 9 / 4 * (1/80 : ℝ))) := by gcongr
      _ = (1/32) * (ρ * N ^ (1 - (1/80 : ℝ))) * (T1 * ψ₀⁻¹ * N ^ (-2 + 4 * (1/80 : ℝ))) := by
        rw [hexp3]; ring
      _ ≤ (1/32) * (ρ * N ^ (1 - (1/80 : ℝ))) * 1 := by gcongr
      _ ≤ (1/2) * (N ^ (1 - (1/80 : ℝ)) * ρ) := by linarith [hρX0]
  rw [haF']; linarith [hA, hB]

set_option maxHeartbeats 800000 in
-- 245372 heartbeats: 21 `linarith`, 16 `positivity`, 12 `gcongr`; 131-line proof, 27-line statement
/-- Numerical bounds on the stretching, buoyancy and phase budgets `μ₁`, `κ₁`, `N₀ φ_F` and the
gradient error `E` of the base run in terms of `ρ`. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n5 (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκA : κ * A0 = 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF Ω1 μ1 κ1 E : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) (hΩ1 : Ω1 = κ * A0 * T1)
    (hμ1 : μ1 = 2 * (2 * ((r₀ + ρc) / (r₀ / 4)) * ρn + 8 / 7 * Ω1 * (N0 * φF / N0)) / r₀)
    (hκ1 : κ1 = (A0 / N0 * (N0 * φF)) / (κ * r₀ ^ 3 / 2) * (1 + 5.1 * ((ρc + ρn) / r₀)) +
      5.1 * ((ρc + ρn) / r₀))
    (hE : E = 2 * ρ * (4 / r₀) + Ω1 * (2 * ρ / r₀ + (N0 * φF) ^ 2 + 2 * (N0 * φF) / (N0 * r₀))) :
    μ1 ≤ ρ ∧ κ1 ≤ ρ ∧ N0 * φF ≤ ρ ∧ 0 ≤ μ1 ∧ 0 ≤ κ1 ∧ 0 ≤ E ∧ N0 * φF ≤ 1 ∧
    μ1 ≤ ρ * (33 / 100) ∧ κ1 ≤ ρ * (41 / 100) ∧ N0 * φF ≤ ρ * 1e-30 ∧
    E ≤ ρ * (5e5 * Real.log N ^ 2) ∧
    φF ≤ ρ * (ρ * Real.log N) ∧ κ1 ≤ 1e-3 ∧ N0 * φF ≤ 1e-3 ∧ μ1 ≤ ρ / 2 := by
  obtain ⟨hNp, hρ0, hL5, _, hT10, hT1L, hN0sq, _, _, hρ94, hρr, _, _, _, _, hρc0, hρn0, hρ1, hσ316,
      _, hN0L, hA0L, hr0L, hriL, hkrL, hliL, hσL, _, hρn64, hρnr, hρcr, hTh5, hTh402, hρℓ, hφF0⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, _, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hL0 : 0 ≤ L := by linarith
  have hN00 : 0 < N0 := by linarith
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have tiny : ∀ X c : ℝ, 0 ≤ c → X ≤ c * L ^ 20 → ρ * X ≤ c * 1e-30 := by
    intro X c hc hX
    calc ρ * X ≤ ρ * (c * L ^ 20) := mul_le_mul_of_nonneg_left hX hρ0.le
      _ = c * 1e-30 * (ρ * (L ^ 20 * 1e30)) := by ring
      _ ≤ c * 1e-30 * 1 := by gcongr
      _ = c * 1e-30 := mul_one _
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have hρLk : ∀ k : ℕ, k ≤ 20 → ρ * L ^ k ≤ 1e-30 := fun k hk ↦ by
    have := tiny (L ^ k) 1 zero_le_one (by rw [one_mul]; exact hLk k hk); linarith
  have hrL : r₀⁻¹ ≤ L := hriL
  have hrL1 : 1 ≤ r₀ * L := by
    have := mul_le_mul_of_nonneg_left hriL hr₀.le; rwa [mul_inv_cancel₀ hr₀.ne'] at this
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL1 hL0; rw [mul_one, ← pow_two] at this; exact this
  have hφ : φF ≤ ρ * (ρ * L) := by
    have e : φF = 32 * T1 * ρn * (ρn / r₀) := by rw [hφF]; ring
    rw [e]
    calc 32 * T1 * ρn * (ρn / r₀) ≤ 32 * L * (ρ / 64) * (ρ / 64) := by gcongr
      _ = ρ * (ρ * L) / 128 := by ring
      _ ≤ ρ * (ρ * L) := by
          have : 0 ≤ ρ * (ρ * L) := by positivity
          linarith
  have hρL : ρ * L ≤ 1e-30 := by have := hρLk 1 (by norm_num); rwa [pow_one] at this
  have hφ' : φF ≤ ρ * 1e-30 := hφ.trans (mul_le_mul_of_nonneg_left hρL hρ0.le)
  have hNφ : N0 * φF ≤ ρ * 1e-30 := by
    calc N0 * φF ≤ L * (ρ * (ρ * L)) := mul_le_mul hN0L hφ hφF0 hL0
      _ = ρ * (ρ * L ^ 2) := by ring
      _ ≤ ρ * 1e-30 := mul_le_mul_of_nonneg_left (hρLk 2 (by norm_num)) hρ0.le
  have hNφ0 : 0 ≤ N0 * φF := by positivity
  have hρe : ρ * 1e-30 ≤ ρ := by linarith [hρ0]
  have hΩ : Ω1 = 1e5 * T1 := by rw [hΩ1, hκA]
  have hΩ0 : 0 ≤ Ω1 := by rw [hΩ]; positivity
  have hΩL : Ω1 ≤ 1e5 * L := by rw [hΩ]; linarith
  have hX5 : (r₀ + ρc) / (r₀ / 4) ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    have : ρc ≤ r₀ / 4 := by linarith
    linarith
  have hX0 : 0 ≤ (r₀ + ρc) / (r₀ / 4) := by positivity
  have hNN : N0 * φF / N0 = φF := mul_div_cancel_left₀ φF hN00.ne'
  have hμeq : μ1 = 4 * ((r₀ + ρc) / (r₀ / 4)) * (ρn / r₀) + 16 / 7 * Ω1 * φF * r₀⁻¹ := by grind
  have hμ0 : 0 ≤ μ1 := by rw [hμeq]; positivity
  have hμ : μ1 ≤ ρ * (33 / 100) := by
    rw [hμeq]
    have h1 : 4 * ((r₀ + ρc) / (r₀ / 4)) * (ρn / r₀) ≤ 4 * 5 * (ρ / 64) := by gcongr
    have h2 : 16 / 7 * Ω1 * φF * r₀⁻¹ ≤ 16 / 7 * (1e5 * L) * (ρ * (ρ * L)) * L := by gcongr
    have h3 : 16 / 7 * (1e5 * L) * (ρ * (ρ * L)) * L = (16 / 7 * 1e5) * ρ * (ρ * L ^ 3) := by ring
    have h4 : ρ * L ^ 3 ≤ 1e-30 := hρLk 3 (by norm_num)
    have h5 : (16 / 7 * 1e5) * ρ * (ρ * L ^ 3) ≤ (16 / 7 * 1e5) * ρ * 1e-30 := by gcongr
    linarith [hρ0]
  have hS : (ρc + ρn) / r₀ ≤ ρ * (5 / 64) := by rw [add_div]; linarith
  have hS0 : 0 ≤ (ρc + ρn) / r₀ := by positivity
  have hS1 : (ρc + ρn) / r₀ ≤ 5 / 64 := hS.trans (by linarith [hρ1, hρ0])
  have hd0 : 0 < κ * r₀ ^ 3 / 2 := by positivity
  have hAN : A0 / N0 * (N0 * φF) = A0 * φF := by grind
  have hκL : 1e5 ≤ κ * L := by rw [← hκA]; exact mul_le_mul_of_nonneg_left hA0L hκ.le
  have hdlow : ρ * (ρ * L ^ 2) ≤ ρ * (ρ * L ^ 6) * (κ * r₀ ^ 3 / 2) := by
    have h1 : (1 : ℝ) ≤ (r₀ * L) ^ 3 := one_le_pow₀ hrL1
    have h2 : 1e5 * 1 ≤ (κ * L) * (r₀ * L) ^ 3 := mul_le_mul hκL h1 zero_le_one (by positivity)
    have h3 : ρ * (ρ * L ^ 6) * (κ * r₀ ^ 3 / 2) =
        ρ * (ρ * L ^ 2) * ((κ * L) * (r₀ * L) ^ 3 / 2) := by ring
    rw [h3]
    have h4 : 0 ≤ ρ * (ρ * L ^ 2) := by positivity
    exact le_mul_of_one_le_right h4 (by linarith [h2])
  have hfrac : A0 / N0 * (N0 * φF) / (κ * r₀ ^ 3 / 2) ≤ ρ * (ρ * L ^ 6) := by
    rw [hAN, div_le_iff₀ hd0]
    calc A0 * φF ≤ L * (ρ * (ρ * L)) := mul_le_mul hA0L hφ hφF0 hL0
      _ = ρ * (ρ * L ^ 2) := by ring
      _ ≤ ρ * (ρ * L ^ 6) * (κ * r₀ ^ 3 / 2) := hdlow
  have hfrac0 : 0 ≤ A0 / N0 * (N0 * φF) / (κ * r₀ ^ 3 / 2) := by rw [hAN]; positivity
  have hκ10 : 0 ≤ κ1 := by rw [hκ1]; positivity
  have hκb : κ1 ≤ ρ * (41 / 100) := by
    rw [hκ1]
    have h1 : A0 / N0 * (N0 * φF) / (κ * r₀ ^ 3 / 2) * (1 + 5.1 * ((ρc + ρn) / r₀)) ≤
        (ρ * (ρ * L ^ 6)) * (1 + 5.1 * (5 / 64)) := by
      gcongr
    have h2 : ρ * L ^ 6 ≤ 1e-30 := hρLk 6 (by norm_num)
    have h3 : (ρ * (ρ * L ^ 6)) * (1 + 5.1 * (5 / 64)) ≤
        (ρ * 1e-30) * (1 + 5.1 * (5 / 64)) := by gcongr
    linarith [hS, hρ0]
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEb : E ≤ ρ * (5e5 * L ^ 2) := by
    rw [hE]
    have h1 : 2 * ρ * (4 / r₀) ≤ 2 * ρ * (4 * L) := by rw [div_eq_mul_inv]; gcongr
    have h2 : 2 * ρ / r₀ ≤ 2 * ρ * L := by rw [div_eq_mul_inv]; gcongr
    have h3 : (N0 * φF) ^ 2 ≤ ρ := by
      have : N0 * φF ≤ ρ := hNφ.trans hρe
      calc (N0 * φF) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hNφ0 this 2
        _ = ρ * ρ := pow_two ρ
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ1 hρ0.le
        _ = ρ := mul_one ρ
    have h4 : 2 * (N0 * φF) / (N0 * r₀) = 2 * φF * r₀⁻¹ := by cas
    have h5 : 2 * (N0 * φF) / (N0 * r₀) ≤ ρ := by
      rw [h4]
      calc 2 * φF * r₀⁻¹ ≤ 2 * (ρ * (ρ * L)) * L := by gcongr
        _ = 2 * ρ * (ρ * L ^ 2) := by ring
        _ ≤ 2 * ρ * 1e-30 := by gcongr; exact hρLk 2 (by norm_num)
        _ ≤ ρ := by linarith
    have h6 : 2 * ρ / r₀ + (N0 * φF) ^ 2 + 2 * (N0 * φF) / (N0 * r₀) ≤ 2 * ρ * L + ρ + ρ := by
      linarith
    have h7 : Ω1 * (2 * ρ / r₀ + (N0 * φF) ^ 2 + 2 * (N0 * φF) / (N0 * r₀)) ≤
        (1e5 * L) * (2 * ρ * L + ρ + ρ) :=
      mul_le_mul hΩL h6 (by positivity) (by positivity)
    have h9 : ρ * (2e5 * L ^ 2 + 2e5 * L) ≤ ρ * (4e5 * L ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hρ0.le; linarith [hLL]
    linarith
  have hμρ : μ1 ≤ ρ / 2 := hμ.trans (by linarith)
  have hκρ : κ1 ≤ ρ := hκb.trans (by linarith)
  have hNφρ : N0 * φF ≤ ρ := hNφ.trans hρe
  exact ⟨hμρ.trans (by linarith), hκρ, hNφρ, hμ0, hκ10, hE0, hNφρ.trans hρ1, hμ, hκb, hNφ, hEb, hφ,
    hκρ.trans (hρtiny.trans (by norm_num)), hNφρ.trans (hρtiny.trans (by norm_num)), hμρ⟩

set_option maxHeartbeats 800000 in
-- 203145 heartbeats: 23 `norm_num`, 17 `linarith`, 8 `gcongr`; 106-line proof, 32-line statement
/-- Numerical bounds that put the base budgets into the additive box: `24 μ₁ t + ... ≤ 0.0002`,
`8 E t ≤ 10⁻⁴ ψ₀` and the related products. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n6 (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκA : κ * A0 = 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF Ω1 μ1 κ1 E : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) (hΩ1 : Ω1 = κ * A0 * T1)
    (hμ1 : μ1 = 2 * (2 * ((r₀ + ρc) / (r₀ / 4)) * ρn + 8 / 7 * Ω1 * (N0 * φF / N0)) / r₀)
    (hκ1 : κ1 = (A0 / N0 * (N0 * φF)) / (κ * r₀ ^ 3 / 2) * (1 + 5.1 * ((ρc + ρn) / r₀)) +
      5.1 * ((ρc + ρn) / r₀))
    (hE : E = 2 * ρ * (4 / r₀) + Ω1 * (2 * ρ / r₀ + (N0 * φF) ^ 2 + 2 * (N0 * φF) / (N0 * r₀))) :
    ∀ t : ℝ, 0 ≤ t → t ≤ T1 →
      4 * (μ1 * t + κ1) + 4 * (E * (8 / ψ₀) * t) + 4 * (N0 * φF) ≤ 0.0008 ∧
      E * (8 / ψ₀) * t ≤ 1e-4 ∧
      24 * μ1 * t + 8 * (8 / ψ₀) * (1 + 16 / ψ₀) * E / σ₀ ≤ 1e-10 ∧
      24 * μ1 * t + 8 * (8 / ψ₀) * (1 + 16 / ψ₀) * E / σ₀ ≤ 0.0002 ∧
      E * t * 8 ≤ ψ₀ * 1e-4 ∧
      E * t * (1 + σ₀ * t) ≤ ψ₀ ^ 2 * 1e-6 ∧
      (μ1 + κ1 + E) * ((1 + t) ^ 2 * (1 + σ₀ * t) * (1 + 16 / ψ₀) ^ 2) ≤ 1e-7 * ψ₀ ^ 2 ∧
      μ1 * t ≤ 1e-4 := by
  obtain ⟨-, hκρ, hNφρ, _, _, hE0, -, hμ, hκb, hNφ, hEb, hφ, -, -, -⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n5 N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκA hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1
      ρc ρn Cl aF U φF Ω1 μ1 κ1 E hρ hT1 hρc hρn hCldef haF hU hφF hΩ1 hμ1 hκ1 hE
  obtain ⟨hNp, hρ0, hL5, _, _, hT1L, hN0sq, _, _, hρ94, _, _, _, _, _, _, _, _, hσ316, hσ317, hN0L,
      hA0L, hr0L, hriL, hkrL, hliL, hσL, _, _, _, _, hTh5, hTh402, _, _⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, _, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hL0 : 0 ≤ L := by linarith
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have tiny : ∀ X c : ℝ, 0 ≤ c → X ≤ c * L ^ 20 → ρ * X ≤ c * 1e-30 := by
    intro X c hc hX
    calc ρ * X ≤ ρ * (c * L ^ 20) := mul_le_mul_of_nonneg_left hX hρ0.le
      _ = c * 1e-30 * (ρ * (L ^ 20 * 1e30)) := by ring
      _ ≤ c * 1e-30 * 1 := by gcongr
      _ = c * 1e-30 := mul_one _
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have hψL1 : 1 ≤ L * ψ₀ := by
    have := mul_le_mul_of_nonneg_right hψL hψ0.le; rwa [inv_mul_cancel₀ hψ0.ne'] at this
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL1 hL0; rw [mul_one, ← pow_two] at this; exact this
  intro t ht0 htT
  have htL : t ≤ L := htT.trans hT1L
  have hψ8 : 8 / ψ₀ ≤ 8 * L := by rw [div_eq_mul_inv]; linarith
  have hψ16 : 1 + 16 / ψ₀ ≤ 17 * L := by rw [div_eq_mul_inv]; linarith
  have h1t : 1 + t ≤ 2 * L := by linarith
  have hσt : 1 + σ₀ * t ≤ 318 * L := by
    have := mul_le_mul_of_nonneg_right hσ317 ht0; linarith
  have pμt : μ1 * t ≤ ρ * ((33 / 100) * L) := by
    calc μ1 * t ≤ (ρ * (33 / 100)) * L := mul_le_mul hμ htL ht0 (by positivity)
      _ = ρ * ((33 / 100) * L) := by ring
  have pE8t : E * (8 / ψ₀) * t ≤ ρ * (4e6 * L ^ 4) := by
    calc E * (8 / ψ₀) * t ≤ (ρ * (5e5 * L ^ 2)) * (8 * L) * L := by gcongr
      _ = ρ * (4e6 * L ^ 4) := by ring
  have pE3 : 8 * (8 / ψ₀) * (1 + 16 / ψ₀) * E / σ₀ ≤ ρ * (5.44e8 * L ^ 4) := by
    have hEσ : E / σ₀ ≤ E := div_le_self hE0 (by linarith)
    calc 8 * (8 / ψ₀) * (1 + 16 / ψ₀) * E / σ₀ = 8 * (8 / ψ₀) * (1 + 16 / ψ₀) * (E / σ₀) := by ring
      _ ≤ 8 * (8 * L) * (17 * L) * (ρ * (5e5 * L ^ 2)) := by gcongr; exact hEσ.trans hEb
      _ = ρ * (5.44e8 * L ^ 4) := by ring
  have pEt8 : E * t * 8 ≤ ρ * (4e6 * L ^ 3) := by
    calc E * t * 8 ≤ (ρ * (5e5 * L ^ 2)) * L * 8 := by gcongr
      _ = ρ * (4e6 * L ^ 3) := by ring
  have pEtσ : E * t * (1 + σ₀ * t) ≤ ρ * (1.59e8 * L ^ 4) := by
    calc E * t * (1 + σ₀ * t) ≤ (ρ * (5e5 * L ^ 2)) * L * (318 * L) := by gcongr
      _ = ρ * (1.59e8 * L ^ 4) := by ring
  have psum : μ1 + κ1 + E ≤ ρ * (6e5 * L ^ 2) := by
    have h0 : (33 / 100 : ℝ) + 41 / 100 ≤ 1e5 * L ^ 2 := by linarith [hL2]
    have := mul_le_mul_of_nonneg_left h0 hρ0.le
    linarith [hμ, hκb, hEb]
  have pbig : (μ1 + κ1 + E) * ((1 + t) ^ 2 * (1 + σ₀ * t) * (1 + 16 / ψ₀) ^ 2) ≤
      ρ * (2.3e11 * L ^ 7) := by
    have hb : (1 + t) ^ 2 * (1 + σ₀ * t) * (1 + 16 / ψ₀) ^ 2 ≤
        (2 * L) ^ 2 * (318 * L) * (17 * L) ^ 2 := by gcongr
    calc (μ1 + κ1 + E) * ((1 + t) ^ 2 * (1 + σ₀ * t) * (1 + 16 / ψ₀) ^ 2)
        ≤ (ρ * (6e5 * L ^ 2)) * ((2 * L) ^ 2 * (318 * L) * (17 * L) ^ 2) :=
          mul_le_mul psum hb (by positivity) (by positivity)
      _ = ρ * (220564800000 * L ^ 7) := by ring
      _ ≤ ρ * (2.3e11 * L ^ 7) := by gcongr; norm_num
  have T : ∀ c : ℝ, ∀ k : ℕ, 0 ≤ c → k ≤ 20 → ρ * (c * L ^ k) ≤ c * 1e-30 := fun c k hc hk ↦
    tiny (c * L ^ k) c hc (mul_le_mul_of_nonneg_left (hLk k hk) hc)
  have q1 := T (33 / 100) 1 (by norm_num) (by norm_num)
  have q2 := T 4e6 4 (by norm_num) (by norm_num)
  have q3 := T 5.44e8 4 (by norm_num) (by norm_num)
  have q4 := T 4e6 3 (by norm_num) (by norm_num)
  have q5 := T 1.59e8 4 (by norm_num) (by norm_num)
  have q6 := T 2.3e11 7 (by norm_num) (by norm_num)
  rw [pow_one] at q1
  have hκe : κ1 ≤ 1e-130 := hκρ.trans hρtiny
  have hNφe : N0 * φF ≤ 1e-130 := hNφρ.trans hρtiny
  refine ⟨by linarith [pμt, q1, pE8t, q2, hκe, hNφe], by linarith [pE8t, q2],
      by linarith [pμt, q1, pE3, q3],
    by linarith [pμt, q1, pE3, q3], ?_, ?_, ?_, by linarith [pμt, q1]⟩
  · have h1 : E * t * 8 ≤ ρ * (4e6 * L ^ 3) * (L * ψ₀) :=
      pEt8.trans (le_mul_of_one_le_right (by positivity) hψL1)
    have h2 : ρ * (4e6 * L ^ 3) * (L * ψ₀) = (ρ * (4e6 * L ^ 4)) * ψ₀ := by ring
    have h3 := mul_le_mul_of_nonneg_right (T 4e6 4 (by norm_num) (by norm_num)) hψ0.le
    rw [h2] at h1
    linarith [h1, h3, sq_nonneg ψ₀]
  · have h1 : E * t * (1 + σ₀ * t) ≤ ρ * (1.59e8 * L ^ 4) * (L * ψ₀) ^ 2 :=
      pEtσ.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hψL1))
    have h2 : ρ * (1.59e8 * L ^ 4) * (L * ψ₀) ^ 2 = (ρ * (1.59e8 * L ^ 6)) * ψ₀ ^ 2 := by ring
    have h3 := mul_le_mul_of_nonneg_right (T 1.59e8 6 (by norm_num) (by norm_num)) (sq_nonneg ψ₀)
    rw [h2] at h1
    linarith [h1, h3, sq_nonneg ψ₀]
  · have h1 : (μ1 + κ1 + E) * ((1 + t) ^ 2 * (1 + σ₀ * t) * (1 + 16 / ψ₀) ^ 2) ≤
        ρ * (2.3e11 * L ^ 7) * (L * ψ₀) ^ 2 :=
      pbig.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hψL1))
    have h2 : ρ * (2.3e11 * L ^ 7) * (L * ψ₀) ^ 2 = (ρ * (2.3e11 * L ^ 9)) * ψ₀ ^ 2 := by ring
    have h3 := mul_le_mul_of_nonneg_right (T 2.3e11 9 (by norm_num) (by norm_num)) (sq_nonneg ψ₀)
    rw [h2] at h1
    linarith [h1, h3, sq_nonneg ψ₀]

set_option maxHeartbeats 800000 in
-- 226321 heartbeats: 15 `norm_num`, 15 `linarith`, 9 `gcongr`; 131-line proof, 25-line statement
/-- Numerical bound on the node velocity budget `U` by `N^(-2+2β)` times the gauges, and
`T₁/ψ₀ ≥ 100`. -/
private theorem base_alongRun_ring_s_tr_5_aux_num_U
    (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hQ1 : 0 ≤ Csh * Real.log N ^ Csh) (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hcensus : (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) ^ 2 * Gg ^ 2 *
      (1 + (Lf + 4 / ψ₀)) ^ 4 * (1 + 5 / ψ₀) ^ 2 * Real.log N ^ 2 ≤ Gd / 2)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) :
    U ≤ 25 * T1 * ψ₀⁻¹ * (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) ^ 2 * Gg ^ 2 *
      N ^ (-2 + 2 * β) ∧
    (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) ≤ Gd ∧ 100 ≤ T1 * ψ₀⁻¹ := by
  obtain ⟨hNp, hρ0, hL5, _, hT10, hT1L, hN0sq, _, _, hρ94, _, _, _, _, hT11, _, hρn0, _, _, _, hN0L,
      hA0L, hr0L, hriL, hkrL, hliL, hσL, hCl0, hρn64, _, _, hTh5, hTh402, _, _⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, hN1, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1 with hQdef
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hL0 : 0 ≤ L := by linarith
  have hGg0 : 0 < Gg := by linarith
  have hψinv : 0 < ψ₀⁻¹ := inv_pos.2 hψ0
  have hQ1' : 1 ≤ Q := by rw [hQdef]; linarith
  have hClQ : Cl ≤ Q := by rw [hCldef, hQdef]; linarith
  have hTh1 : 1 ≤ 1 + Th := by linarith
  have hψ5 : 1 ≤ 1 + 5 / ψ₀ := by grind
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have hGd0 : 0 < Gd := by linarith
  have hNinv : N * N⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
  have e1 : N ^ (1/80 : ℝ) * N ^ (-2 + (1/80 : ℝ)) = N ^ (-2 + 2 * (1/80 : ℝ)) := by
    rw [← Real.rpow_add hN]; norm_num
  set Np := N ^ (-2 + 2 * (1/80 : ℝ))
  have hUeq : U = Cl * Gg * Np + 16 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl ^ 2 * Gg ^ 2 * Np +
      128 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl * Gg ^ 4 * ρn ^ 2 * N ^ (1/80 : ℝ) +
        2 * Cl * Gg * N ^ (-(1/80 : ℝ)) * ρn := by
    grind
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by cega
  have hrest1 : (1 : ℝ) ≤ Gg ^ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hGg) (one_le_pow₀ hTh1))
      (one_le_pow₀ hψ5)) (one_le_pow₀ hL1)
  have hQGd : Q ≤ Gd := by
    have h1 : Q ≤ Q ^ 2 := le_self_pow₀ hQ1' (by norm_num)
    have h2 : Q ^ 2 ≤ Q ^ 2 * (Gg ^ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2) :=
      le_mul_of_one_le_right (by positivity) hrest1
    linarith [hcensus]
  have hClGd : Cl ≤ Gd := hClQ.trans hQGd
  have hGgGd : Gg ≤ Gd := hGgv.trans hGvd
  have hGdpow : ∀ k : ℕ, Gd ^ k ≤ N ^ ((1/80 : ℝ) / 4 * k) := fun k ↦
    calc Gd ^ k ≤ (N ^ ((1/80 : ℝ) / 4)) ^ k := pow_le_pow_left₀ hGd0.le hSLd k
      _ = N ^ ((1/80 : ℝ) / 4 * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  have hNp0 : 0 < Np := hNp
  have hρNp : ρ = Np * Gd := hρ
  have b1 : Cl * Gg * Np ≤ Q ^ 2 * Gg ^ 2 * Np := by
    have : Cl * Gg ≤ Q ^ 2 * Gg ^ 2 :=
      mul_le_mul (hClQ.trans (le_self_pow₀ hQ1' (by norm_num))) (le_self_pow₀ hGg (by norm_num))
          hGg0.le (by positivity)
    exact mul_le_mul_of_nonneg_right this hNp0.le
  have b2 : 16 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl ^ 2 * Gg ^ 2 * Np ≤
      24 * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np := by
    have hCl2 : Cl ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hCl0 hClQ 2
    calc 16 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl ^ 2 * Gg ^ 2 * Np ≤
          16 * (3/2) * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np := by gcongr
      _ = 24 * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np := by ring
  have b3 : 128 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl * Gg ^ 4 * ρn ^ 2 * N ^ (1/80 : ℝ) ≤
      (1/20) * Np := by
    have hρn2 : ρn ^ 2 ≤ (ρ / 64) ^ 2 := pow_le_pow_left₀ hρn0 hρn64 2
    have hG4 : Gg ^ 4 ≤ Gd ^ 4 := pow_le_pow_left₀ hGg0.le hGgGd 4
    have step1 : 128 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl * Gg ^ 4 * ρn ^ 2 * N ^ (1/80 : ℝ) ≤
        128 * (3/2) * T1 * ψ₀⁻¹ * Gd * Gd ^ 4 * (ρ / 64) ^ 2 * N ^ (1/80 : ℝ) := by gcongr
    have step2 : 128 * (3/2) * T1 * ψ₀⁻¹ * Gd * Gd ^ 4 * (ρ / 64) ^ 2 * N ^ (1/80 : ℝ) =
        (3/64) * (T1 * ψ₀⁻¹) * (Gd ^ 6 * ρ * N ^ (1/80 : ℝ)) * Np := by rw [hρNp]; ring
    have hG6 : Gd ^ 6 ≤ N ^ ((1/80 : ℝ) / 4 * (6 : ℕ)) := hGdpow 6
    have step3 : Gd ^ 6 * ρ * N ^ (1/80 : ℝ) ≤
        N ^ ((1/80 : ℝ) / 4 * (6 : ℕ)) * N ^ (-2 + 9 / 4 * (1/80 : ℝ)) * N ^ (1/80 : ℝ) := by
      gcongr
    have eexp : N ^ ((1/80 : ℝ) / 4 * (6 : ℕ)) * N ^ (-2 + 9 / 4 * (1/80 : ℝ)) * N ^ (1/80 : ℝ) =
        N ^ (-2 + 19 / 4 * (1/80 : ℝ)) := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
    have hsm : (T1 * ψ₀⁻¹) * N ^ (-2 + 19 / 4 * (1/80 : ℝ)) ≤ 1 := by
      have h1 : T1 * ψ₀⁻¹ ≤ L ^ 20 * 1e30 := by
        have e1' : T1 * ψ₀⁻¹ ≤ L * L := mul_le_mul hT1L hψL hψinv.le hL0
        have e2 : L * L ≤ L ^ 20 := by rw [← pow_two]; exact hLk 2 (by norm_num)
        linarith
      calc (T1 * ψ₀⁻¹) * N ^ (-2 + 19 / 4 * (1/80 : ℝ)) ≤
            (L ^ 20 * 1e30) * N ^ (-2 + 19 / 4 * (1/80 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN.le _)
        _ = N ^ (-2 + 19 / 4 * (1/80 : ℝ)) * (L ^ 20 * 1e30) := mul_comm _ _
        _ ≤ 1 := hM2 _ (by norm_num)
    calc 128 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl * Gg ^ 4 * ρn ^ 2 * N ^ (1/80 : ℝ)
        ≤ (3/64) * (T1 * ψ₀⁻¹) * (Gd ^ 6 * ρ * N ^ (1/80 : ℝ)) * Np := step1.trans (le_of_eq step2)
      _ ≤ (3/64) * (T1 * ψ₀⁻¹) * (N ^ (-2 + 19 / 4 * (1/80 : ℝ))) * Np := by rw [← eexp]; gcongr
      _ = (3/64) * ((T1 * ψ₀⁻¹) * N ^ (-2 + 19 / 4 * (1/80 : ℝ))) * Np := by ring
      _ ≤ (3/64) * 1 * Np := by gcongr
      _ ≤ (1/20) * Np := by linarith [hNp0.le]
  have b4 : 2 * Cl * Gg * N ^ (-(1/80 : ℝ)) * ρn ≤ (1/32) * Np := by
    have step1 : 2 * Cl * Gg * N ^ (-(1/80 : ℝ)) * ρn ≤
        2 * Gd * Gd * N ^ (-(1/80 : ℝ)) * (ρ / 64) := by gcongr
    have step2 : 2 * Gd * Gd * N ^ (-(1/80 : ℝ)) * (ρ / 64) =
        (1/32) * (Gd ^ 3 * N ^ (-(1/80 : ℝ))) * Np := by rw [hρNp]; ring
    have hG3 : Gd ^ 3 ≤ N ^ ((1/80 : ℝ) / 4 * (3 : ℕ)) := hGdpow 3
    have eexp : N ^ ((1/80 : ℝ) / 4 * (3 : ℕ)) * N ^ (-(1/80 : ℝ)) = N ^ (-(1/320 : ℝ)) := by
      rw [← Real.rpow_add hN]; norm_num
    have hle1 : N ^ (-(1/320 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    calc 2 * Cl * Gg * N ^ (-(1/80 : ℝ)) * ρn ≤
          (1/32) * (Gd ^ 3 * N ^ (-(1/80 : ℝ))) * Np := step1.trans (le_of_eq step2)
      _ ≤ (1/32) * (N ^ ((1/80 : ℝ) / 4 * (3 : ℕ)) * N ^ (-(1/80 : ℝ))) * Np := by gcongr
      _ = (1/32) * N ^ (-(1/320 : ℝ)) * Np := by rw [eexp]
      _ ≤ (1/32) * 1 * Np := by gcongr
      _ = (1/32) * Np := by ring
  have hψ100' : (100 : ℝ) ≤ ψ₀⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hψ0]; linarith
  have hTψ : 100 ≤ T1 * ψ₀⁻¹ :=
    calc (100 : ℝ) = 1 * 100 := by norm_num
      _ ≤ T1 * ψ₀⁻¹ := mul_le_mul hT11 hψ100' (by norm_num) hT10.le
  have hQG1 : 1 ≤ Q ^ 2 * Gg ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1') (one_le_pow₀ hGg)
  refine ⟨?_, hQGd, hTψ⟩
  rw [hUeq]
  have hsum : Cl * Gg * Np + 16 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl ^ 2 * Gg ^ 2 * Np +
      128 * Real.sqrt 2 * T1 * ψ₀⁻¹ * Cl * Gg ^ 4 * ρn ^ 2 * N ^ (1/80 : ℝ) +
        2 * Cl * Gg * N ^ (-(1/80 : ℝ)) * ρn ≤
      Q ^ 2 * Gg ^ 2 * Np + 24 * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np + (1/20) * Np + (1/32) * Np := by
        linarith [b1, b2, b3, b4]
  refine hsum.trans ?_
  have h1 : (1/20 + 1/32) * Np ≤ (1/10) * (Q ^ 2 * Gg ^ 2) * Np := by
    have := mul_le_mul_of_nonneg_right hQG1 hNp0.le; linarith
  have h2 : (11/10) * ((Q ^ 2 * Gg ^ 2) * Np) ≤ (T1 * ψ₀⁻¹) * ((Q ^ 2 * Gg ^ 2) * Np) := by
    have : 0 ≤ (Q ^ 2 * Gg ^ 2) * Np := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith [hTψ]) this
  linarith [h1, h2]

set_option maxHeartbeats 1000000 in
-- 328759 heartbeats: 30 `linarith`, 15 `positivity`, 15 `gcongr`; 190-line proof, 28-line statement
/-- Numerical bounds that close the confinement of the centre and node 1: the drift rates times the
run length stay below `ρ_c/2` and `ρ_n/2`. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n15 (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hQ1 : 0 ≤ Csh * Real.log N ^ Csh) (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hcensus : (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) ^ 2 * Gg ^ 2 *
      (1 + (Lf + 4 / ψ₀)) ^ 4 * (1 + 5 / ψ₀) ^ 2 * Real.log N ^ 2 ≤ Gd / 2)
    (hcensusV : (Csh * Real.log N ^ Csh + Cnv * Real.log N ^ Cnv + 1) * Gg * (1 + (Lf + 4 / ψ₀)) ^
      2 * (1 + 5 / ψ₀) * 4 ≤ Gv)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀)
    (Ω3 ε : ℝ) (hΩ3 : Ω3 = 33 / 10 * σ₀) (hε : ε = 4 / r₀ * 1 * ρn ^ 2) :
    (U * (1 + 8 / 7 * Ω3 * T1) ≤ 8 * N ^ (-2 + 2 * β) * Gv ^ 2 ∧
      (8 / 7 * Ω3 * U * T1 + U) / (r₀ / 2) ≤ ρ) ∧
    ((8 / 7 * Ω3 * U * T1 + U) * T1 ≤ ρc / 2 ∧
      (ε * T1 + U * T1) + (8 / 7 * Ω3 * (ε + U) * T1 + ε + U) * T1 ≤ ρn / 2) := by
  obtain ⟨hUb, hQGd, _⟩ := base_alongRun_ring_s_tr_5_aux_num_U N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀
      R₀ ℓ₀ κ β hβ hN hL hGg hGgv hGvd hQ1 hCl hcensus hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0
      hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hNp, hρ0, hL5, _, hT10, hT1L, hN0sq, hU0, _, hρ94, _, _, _, _, _, _, hρn0, _, hσ316, _,
      hN0L, hA0L, hr0L, hriL, hkrL, hliL, hσL, _, hρn64, hρnr, _, hTh5, hTh402, _, _⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, _, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 < σ₀ := by linarith
  have hψinv : 0 < ψ₀⁻¹ := inv_pos.2 hψ0
  have hTh0 : 0 ≤ Th := by linarith
  have hTh1 : 1 ≤ 1 + Th := by linarith
  have hT1σ : T1 * σ₀ = Th := by rw [hT1]; exact div_mul_cancel₀ _ (ne_of_gt hσ0)
  have hT1Th : T1 ≤ Th := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ σ₀ by linarith) hT10.le
    rw [mul_one, hT1σ] at this
    exact this
  have hψ5 : 1 ≤ 1 + 5 / ψ₀ := by grind
  have hψ5' : ψ₀⁻¹ ≤ 1 + 5 / ψ₀ := by rw [div_eq_mul_inv]; linarith
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have tiny : ∀ X c : ℝ, 0 ≤ c → X ≤ c * L ^ 20 → ρ * X ≤ c * 1e-30 := by
    intro X c hc hX
    calc ρ * X ≤ ρ * (c * L ^ 20) := mul_le_mul_of_nonneg_left hX hρ0.le
      _ = c * 1e-30 * (ρ * (L ^ 20 * 1e30)) := by ring
      _ ≤ c * 1e-30 * 1 := by gcongr
      _ = c * 1e-30 := mul_one _
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have hρLk : ∀ k : ℕ, k ≤ 20 → ρ * L ^ k ≤ 1e-30 := fun k hk ↦ by
    have := tiny (L ^ k) 1 zero_le_one (by rw [one_mul]; exact hLk k hk); linarith
  have hrL1 : 1 ≤ r₀ * L := by
    have := mul_le_mul_of_nonneg_left hriL hr₀.le; rwa [mul_inv_cancel₀ hr₀.ne'] at this
  have hGd0 : 0 < Gd := by linarith
  have hLL : L ≤ L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL1 hL0; rw [mul_one, ← pow_two] at this; exact this
  set Np := N ^ (-2 + 2 * (1/80 : ℝ))
  have hNp0 : 0 < Np := hNp
  have hΩT : 8 / 7 * Ω3 * T1 = 264 / 70 * Th := by rw [hΩ3, ← hT1σ]; ring
  have hK : 1 + 264 / 70 * Th ≤ 38 / 10 * (1 + Th) := by linarith only [hTh0]
  have hK2 : 2 + 264 / 70 * Th ≤ 38 / 10 * (1 + Th) := by linarith only [hTh0]
  have hX0 : 0 ≤ Q ^ 2 * Gg ^ 2 * Np := by positivity
  have hV : U * (1 + 264 / 70 * Th) ≤ 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) := by
    calc U * (1 + 264 / 70 * Th) ≤ (25 * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np) * (38 / 10 * (1 + Th)) :=
          mul_le_mul hUb hK (by positivity) (by positivity)
      _ = 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) := by ring
  have hU38 : U * (38 / 10 * (1 + Th)) ≤ 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) := by
    calc U * (38 / 10 * (1 + Th)) ≤ (25 * T1 * ψ₀⁻¹ * Q ^ 2 * Gg ^ 2 * Np) * (38 / 10 * (1 + Th)) :=
          mul_le_mul_of_nonneg_right hUb (by positivity)
      _ = 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) := by ring
  have hψ100' : (100 : ℝ) ≤ ψ₀⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hψ0]; linarith only [hψ100]
  have hψ501 : (501 : ℝ) ≤ 1 + 5 / ψ₀ := by rw [div_eq_mul_inv]; linarith only [hψ100']
  have hψsq : 2500 * ψ₀⁻¹ ≤ (1 + 5 / ψ₀) ^ 2 := by
    have a : 5 * ψ₀⁻¹ ≤ 1 + 5 / ψ₀ := by rw [div_eq_mul_inv]; linarith only [hψinv]
    have b : (5 * ψ₀⁻¹) ^ 2 ≤ (1 + 5 / ψ₀) ^ 2 := pow_le_pow_left₀ (by positivity) a 2
    have c : 2500 * ψ₀⁻¹ ≤ (5 * ψ₀⁻¹) ^ 2 :=
      calc 2500 * ψ₀⁻¹ = 25 * ψ₀⁻¹ * 100 := by ring
        _ ≤ 25 * ψ₀⁻¹ * ψ₀⁻¹ := mul_le_mul_of_nonneg_left hψ100' (by positivity)
        _ = (5 * ψ₀⁻¹) ^ 2 := by ring
    exact c.trans b
  have hTT : T1 * (1 + Th) ≤ (1 + Th) ^ 4 :=
    calc T1 * (1 + Th) ≤ (1 + Th) * (1 + Th) := by gcongr; linarith only [hT1Th]
      _ = (1 + Th) ^ 2 := by ring
      _ ≤ (1 + Th) ^ 4 := pow_le_pow_right₀ hTh1 (by norm_num)
  have hT2 : T1 ^ 2 * (1 + Th) ≤ (1 + Th) ^ 3 :=
    calc T1 ^ 2 * (1 + Th) ≤ (1 + Th) ^ 2 * (1 + Th) := by gcongr; linarith only [hT1Th]
      _ = (1 + Th) ^ 3 := by ring
  have hGdlow : 2 * (Q ^ 2 * Gg ^ 2) * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2 ≤ Gd := by
    linarith only [hcensus]
  have hm0 : 0 < min r₀ 1 := lt_min hr₀ one_pos
  have hLm : 1 ≤ L * min r₀ 1 := by
    rcases le_total r₀ 1 with h | h
    · rw [min_eq_left h, mul_comm]; exact hrL1
    · rw [min_eq_right h, mul_one]; exact hL1
  have hL2m : L ≤ L ^ 2 * min r₀ 1 := by
    have := mul_le_mul_of_nonneg_left hLm hL0
    rw [mul_one] at this
    linarith only [this, show L * (L * min r₀ 1) = L ^ 2 * min r₀ 1 by ring]
  have hGdm : 2 * (Q ^ 2 * Gg ^ 2) * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ≤ Gd * min r₀ 1 := by
    have h1 : 2 * (Q ^ 2 * Gg ^ 2) * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ≤
        2 * (Q ^ 2 * Gg ^ 2) * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * (L ^ 2 * min r₀ 1) := by gcongr
    have h2 := mul_le_mul_of_nonneg_right hGdlow hm0.le
    linarith only [h1, h2]
  have hcore : 8 / 7 * Ω3 * U * T1 + U = U * (1 + 264 / 70 * Th) := by rw [← hΩT]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hmid : 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) ≤
        128 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * (Q ^ 2 * Gg ^ 2 * Np) := by
      have b : ψ₀⁻¹ ≤ (1 + 5 / ψ₀) ^ 2 := hψ5'.trans (le_self_pow₀ hψ5 (by norm_num))
      calc 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) =
            95 * (T1 * (1 + Th)) * ψ₀⁻¹ * (Q ^ 2 * Gg ^ 2 * Np) := by ring
        _ ≤ 128 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * (Q ^ 2 * Gg ^ 2 * Np) := by gcongr; norm_num
    have hGv2 : (Q * Gg * (1 + Th) ^ 2 * (1 + 5 / ψ₀) * 4) ^ 2 ≤ Gv ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcensusV 2
    rw [hΩT]
    calc U * (1 + 264 / 70 * Th) ≤ 95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) := hV
      _ ≤ 128 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * (Q ^ 2 * Gg ^ 2 * Np) := hmid
      _ = 8 * Np * (Q * Gg * (1 + Th) ^ 2 * (1 + 5 / ψ₀) * 4) ^ 2 := by ring
      _ ≤ 8 * Np * Gv ^ 2 := by gcongr
  · rw [hcore, div_div_eq_mul_div, div_eq_mul_inv]
    have h1 : U * (1 + 264 / 70 * Th) * 2 * r₀⁻¹ ≤
        95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) * 2 * L := by gcongr
    have h2 : 95 * T1 * ψ₀⁻¹ * (1 + Th) * 2 * L ≤ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2 := by
      calc 95 * T1 * ψ₀⁻¹ * (1 + Th) * 2 * L = 190 * (T1 * (1 + Th)) * ψ₀⁻¹ * L := by ring
        _ ≤ (2 * (1 + 5 / ψ₀)) * (1 + Th) ^ 4 * (1 + 5 / ψ₀) * L ^ 2 := by
          gcongr; linarith only [hψ501]
        _ = 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L ^ 2 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 hX0
    have h4 := mul_le_mul_of_nonneg_right hGdlow hNp0.le
    rw [hρ]
    linarith only [h1, h3, h4]
  · rw [hcore, hρc]
    have h1 : U * (1 + 264 / 70 * Th) * T1 ≤
        95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) * T1 :=
      mul_le_mul_of_nonneg_right hV hT10.le
    have h2 : 95 * T1 * ψ₀⁻¹ * (1 + Th) * T1 * 32 ≤ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L := by
      have a : 3040 * ψ₀⁻¹ ≤ 2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L := by
        have : 3040 * ψ₀⁻¹ ≤ 2 * 1 * (1 + 5 / ψ₀) ^ 2 * 1 := by linarith only [hψsq, hψinv.le]
        calc 3040 * ψ₀⁻¹ ≤ 2 * 1 * (1 + 5 / ψ₀) ^ 2 * 1 := this
          _ ≤ 2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L := by gcongr
      calc 95 * T1 * ψ₀⁻¹ * (1 + Th) * T1 * 32 = (T1 ^ 2 * (1 + Th)) * (3040 * ψ₀⁻¹) := by ring
        _ ≤ (1 + Th) ^ 3 * (2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L) :=
          mul_le_mul hT2 a (by positivity) (by positivity)
        _ = 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 hX0
    have h4 := mul_le_mul_of_nonneg_right hGdm hNp0.le
    rw [hρ]
    linarith only [h1, h3, h4]
  · have hcore3 : (ε * T1 + U * T1) + (8 / 7 * Ω3 * (ε + U) * T1 + ε + U) * T1 =
        (ε + U) * T1 * (2 + 264 / 70 * Th) := by
      grind
    rw [hcore3, hρn]
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have hεb : ε ≤ ρ * (ρ / 1024) := by
      have e : ε = 4 * ρn * (ρn / r₀) := by rw [hε]; ring
      rw [e]
      calc 4 * ρn * (ρn / r₀) ≤ 4 * (ρ / 64) * (ρ / 64) := by gcongr
        _ = ρ * (ρ / 1024) := by ring
    have hUpart : U * T1 * (2 + 264 / 70 * Th) ≤ Np * Gd * min r₀ 1 / 256 := by
      have h1 : U * T1 * (2 + 264 / 70 * Th) ≤ U * T1 * (38 / 10 * (1 + Th)) := by gcongr
      have h1' : U * T1 * (38 / 10 * (1 + Th)) = U * (38 / 10 * (1 + Th)) * T1 := by ring
      have h2 : U * (38 / 10 * (1 + Th)) * T1 ≤
          95 * T1 * ψ₀⁻¹ * (1 + Th) * (Q ^ 2 * Gg ^ 2 * Np) * T1 :=
        mul_le_mul_of_nonneg_right hU38 hT10.le
      have h3 : 95 * T1 * ψ₀⁻¹ * (1 + Th) * T1 * 256 ≤ 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L := by
        have a : 24320 * ψ₀⁻¹ ≤ 2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L := by
          have h403 : (403 : ℝ) ≤ 1 + Th := by linarith only [hTh402]
          have : 24320 * ψ₀⁻¹ ≤ 2 * 403 * (1 + 5 / ψ₀) ^ 2 * 1 := by linarith only [hψsq, hψinv.le]
          calc 24320 * ψ₀⁻¹ ≤ 2 * 403 * (1 + 5 / ψ₀) ^ 2 * 1 := this
            _ ≤ 2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L := by gcongr
        calc 95 * T1 * ψ₀⁻¹ * (1 + Th) * T1 * 256 = (T1 ^ 2 * (1 + Th)) * (24320 * ψ₀⁻¹) := by ring
          _ ≤ (1 + Th) ^ 3 * (2 * (1 + Th) * (1 + 5 / ψ₀) ^ 2 * L) :=
            mul_le_mul hT2 a (by positivity) (by positivity)
          _ = 2 * (1 + Th) ^ 4 * (1 + 5 / ψ₀) ^ 2 * L := by ring
      have h4 := mul_le_mul_of_nonneg_right h3 hX0
      have h5 := mul_le_mul_of_nonneg_right hGdm hNp0.le
      linarith only [h1, h1', h2, h4, h5]
    have hεpart : ε * T1 * (2 + 264 / 70 * Th) ≤ Np * Gd * min r₀ 1 / 256 := by
      have h6L : 1 + Th ≤ 6 * L := by linarith only [hTh5, hL1]
      have h1 : ε * T1 * (2 + 264 / 70 * Th) ≤ (ρ * (ρ / 1024)) * L * (38 / 10 * (6 * L)) := by
        calc ε * T1 * (2 + 264 / 70 * Th) ≤ ε * T1 * (38 / 10 * (1 + Th)) := by gcongr
          _ ≤ (ρ * (ρ / 1024)) * L * (38 / 10 * (6 * L)) := by gcongr
      have h2 : (ρ * (ρ / 1024)) * L * (38 / 10 * (6 * L)) =
          ρ * (ρ * L ^ 2) * (228 / 10240) := by ring
      have h3 : ρ * L ^ 2 ≤ ρ * L ^ 3 * min r₀ 1 := by
        have := mul_le_mul_of_nonneg_left hLm (show 0 ≤ ρ * L ^ 2 by positivity)
        rw [mul_one] at this
        linarith only [this, show ρ * L ^ 2 * (L * min r₀ 1) = ρ * L ^ 3 * min r₀ 1 by ring]
      have h4 : ρ * L ^ 3 ≤ 1e-30 := hρLk 3 (by norm_num)
      have h5 : ρ * L ^ 3 * min r₀ 1 ≤ 1e-30 * min r₀ 1 := mul_le_mul_of_nonneg_right h4 hm0.le
      have h6 : ρ * (ρ * L ^ 2) * (228 / 10240) ≤ ρ * (1e-30 * min r₀ 1) * (228 / 10240) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h3.trans h5) hρ0.le) (by norm_num)
      rw [hρ] at h6 h2 h1
      have hpos : 0 ≤ Np * Gd * min r₀ 1 := by positivity
      linarith only [h1, h2, h6, hpos]
    have := add_le_add hεpart hUpart
    have e : (ε + U) * T1 * (2 + 264 / 70 * Th) = ε * T1 * (2 + 264 / 70 * Th) +
        U * T1 * (2 + 264 / 70 * Th) := by ring
    rw [e, hρ]; linarith only [this]

/-- Numerical bounds for the additive box: `4(μ₁ t + κ₁) + 4 E (8/ψ₀) t + 4ρ ≤ 0.0008`, `ρ ≤ 10⁻³`
and `ρ log N ≤ 10⁻³`. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n7 (N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd)
    (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκA : κ * A0 = 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF Ω1 μ1 κ1 E : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) (hΩ1 : Ω1 = κ * A0 * T1)
    (hμ1 : μ1 = 2 * (2 * ((r₀ + ρc) / (r₀ / 4)) * ρn + 8 / 7 * Ω1 * (N0 * φF / N0)) / r₀)
    (hκ1 : κ1 = (A0 / N0 * (N0 * φF)) / (κ * r₀ ^ 3 / 2) * (1 + 5.1 * ((ρc + ρn) / r₀)) +
      5.1 * ((ρc + ρn) / r₀))
    (hE : E = 2 * ρ * (4 / r₀) + Ω1 * (2 * ρ / r₀ + (N0 * φF) ^ 2 + 2 * (N0 * φF) / (N0 * r₀))) :
    (∀ t : ℝ, 0 ≤ t → t ≤ T1 → 4 * (μ1 * t + κ1) + 4 * (E * (8 / ψ₀) * t) + 4 * ρ ≤
      0.0008 ∧ ρ * t ≤ 1e-3) ∧
    ρ ≤ 1e-3 ∧ (N0 * φF) ^ 2 / 2 ≤ ρ ∧ ρ * Real.log N ≤ 1e-3 := by
  obtain ⟨-, hκρ, hNφρ, _, _, _, hNφ1, hμ, _, hNφ, hEb, hφ, -, -, -⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n5 N Gg Gv Gd Csh Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκA hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1
      ρc ρn Cl aF U φF Ω1 μ1 κ1 E hρ hT1 hρc hρn hCldef haF hU hφF hΩ1 hμ1 hκ1 hE
  obtain ⟨hNp, hρ0, hL5, _, _, hT1L, hN0sq, _, _, hρ94, _, _, _, _, _, _, _, _, hσ316, _, hN0L,
      hA0L, hr0L, hriL, hkrL, hliL, hσL, _, _, _, _, hTh5, hTh402, _, hφF0⟩ :=
    base_alongRun_ring_s_tr_5_aux_num_n0 N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β hβ hN hL hGg
      hGgv hGvd hCl hthin hSLd hσ hκ hψ0 hψ100 hψL hLf2 hLfL hN0 hA0 hr₀ hR₀r hℓ₀ hℓR hcore ρ T1 ρc
      ρn Cl aF U φF hρ hT1 hρc hρn hCldef haF hU hφF
  obtain ⟨hM1, hM2, _, hM3⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  subst hβ
  set L := Real.log N
  set Th := Lf + 4 / ψ₀
  set Q := Csh * L ^ Csh + Cnv * L ^ Cnv + 1
  have hN00 : 0 < N0 := by linarith
  have hW : ρ * (L ^ 20 * 1e30) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hρ94 (by positivity)).trans (hM2 _ (by norm_num))
  have hW0 : (1e130 : ℝ) ≤ L ^ 20 * 1e30 := by
    have h : (1e5 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL5 20
    calc (1e130 : ℝ) = (1e5 : ℝ) ^ 20 * 1e30 := by norm_num
      _ ≤ L ^ 20 * 1e30 := by gcongr
  have hρtiny : ρ ≤ 1e-130 := by have := mul_le_mul_of_nonneg_left hW0 hρ0.le; linarith
  have tiny : ∀ X c : ℝ, 0 ≤ c → X ≤ c * L ^ 20 → ρ * X ≤ c * 1e-30 := by
    intro X c hc hX
    calc ρ * X ≤ ρ * (c * L ^ 20) := mul_le_mul_of_nonneg_left hX hρ0.le
      _ = c * 1e-30 * (ρ * (L ^ 20 * 1e30)) := by ring
      _ ≤ c * 1e-30 * 1 := by gcongr
      _ = c * 1e-30 := mul_one _
  have hLk : ∀ k : ℕ, k ≤ 20 → L ^ k ≤ L ^ 20 := hM3
  have hρLk : ∀ k : ℕ, k ≤ 20 → ρ * L ^ k ≤ 1e-30 := fun k hk ↦ by
    have := tiny (L ^ k) 1 zero_le_one (by rw [one_mul]; exact hLk k hk); linarith
  have hNφ0 : 0 ≤ N0 * φF := mul_nonneg hN00.le hφF0
  have hρL1 : ρ * L ≤ 1e-30 := by have := hρLk 1 (by norm_num); rwa [pow_one] at this
  have T : ∀ c : ℝ, ∀ k : ℕ, 0 ≤ c → k ≤ 20 → ρ * (c * L ^ k) ≤ c * 1e-30 := fun c k hc hk ↦
    tiny (c * L ^ k) c hc (mul_le_mul_of_nonneg_left (hLk k hk) hc)
  have q1 := T (33 / 100) 1 (by norm_num) (by norm_num)
  have q2 := T 4e6 4 (by norm_num) (by norm_num)
  rw [pow_one] at q1
  have hκe : κ1 ≤ 1e-130 := hκρ.trans hρtiny
  refine ⟨fun t ht0 htT ↦ ?_, by linarith [hρtiny], ?_, by linarith [hρL1]⟩
  · have htL : t ≤ L := htT.trans hT1L
    have hψ8 : 8 / ψ₀ ≤ 8 * L := by rw [div_eq_mul_inv]; linarith
    have pμt : μ1 * t ≤ ρ * ((33 / 100) * L) := by
      calc μ1 * t ≤ (ρ * (33 / 100)) * L := mul_le_mul hμ htL ht0 (by positivity)
        _ = ρ * ((33 / 100) * L) := by ring
    have pE8t : E * (8 / ψ₀) * t ≤ ρ * (4e6 * L ^ 4) := by
      calc E * (8 / ψ₀) * t ≤ (ρ * (5e5 * L ^ 2)) * (8 * L) * L := by gcongr
        _ = ρ * (4e6 * L ^ 4) := by ring
    have pρt : ρ * t ≤ ρ * L := mul_le_mul_of_nonneg_left htL hρ0.le
    exact ⟨by linarith [pμt, q1, pE8t, q2, hκe, hρtiny], by linarith [pρt, hρL1]⟩
  · have hsq : (N0 * φF) ^ 2 ≤ N0 * φF := by rw [pow_two]; exact mul_le_of_le_one_left hNφ0 hNφ1
    linarith [hsq, hNφρ, sq_nonneg (N0 * φF)]

/-- `C L^C ≤ max(C, 0) L^(max(C, 0))` for `L ≥ 1`. -/
theorem base_alongRun_ring_s_unq_3_aux_guard (C L : ℝ) (hL : 1 ≤ L) :
    C * L ^ C ≤ max C 0 * L ^ max C 0 ∧ 0 ≤ max C 0 * L ^ max C 0 := by
  have hL0 : 0 < L := by linarith
  refine ⟨?_, mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hL0 _).le⟩
  by_cases h : 0 ≤ C
  · rw [max_eq_left h]
  · push Not at h
    rw [max_eq_right h.le, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg h.le (Real.rpow_pos_of_pos hL0 _).le

/-- The gradient error at node 1 is at most `K_ψ ρ (4/r₀) + Ω_B (2ρ/r₀ + κδ² + 2κδ/(N₀ r₀))` when
the phase at node 1 stays below `κδ`. -/
theorem base_alongRun_ring_s_unq_3_aux_epsDΩ {g : RingGeom} {Pr : Profiles} (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (t' Kψ ρ κδ ΩB : ℝ) (cOff X : ℝ → ℝ)
    (hKψ : 0 ≤ Kψ) (hρ : 0 ≤ ρ) (hρR : 4 * ρ ≤ g.R₀) (hκ0 : 0 ≤ κδ) (hΩB : 0 ≤ ΩB)
    (hD : ∀ s ∈ Icc 0 t', X s ≤
      |deriv T'.pl.ψ s| * ‖T'.nodeRel 1 s‖ *
            (1 / g.rad (T'.node 1 s) + g.rad (T'.xc s) / g.rad (T'.node 1 s) ^ 2) +
        |T'.pl.Om0 s| * (|g.r₀ / g.rad (T'.node 1 s) - 1| +
          (g.r₀ / g.rad (T'.node 1 s)) *
            (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.nodeRel 1 s) + cOff s)) ^ 2 / 2 +
          (g.r₀ / (T'.pl.base.N0 * g.rad (T'.node 1 s) ^ 2)) *
            |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.nodeRel 1 s) + cOff s)|))
    (hψK : ∀ s ∈ Icc 0 t', |deriv T'.pl.ψ s| ≤ Kψ) (hrel : ∀ s ∈ Icc 0 t', ‖T'.nodeRel 1 s‖ ≤ ρ)
    (hxc : ∀ s ∈ Icc 0 t', ‖T'.xc s‖ ≤ ρ) (hn1 : ∀ s ∈ Icc 0 t', ‖T'.node 1 s‖ ≤ ρ)
    (hOm0 : ∀ s ∈ Icc 0 t', |T'.pl.Om0 s| ≤ ΩB)
    (hphase : ∀ s ∈ Icc 0 t',
                |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.nodeRel 1 s) + cOff s)| ≤ κδ) :
    0 ≤ Kψ * ρ * (4 / g.r₀) + ΩB * (2 * ρ / g.r₀ + κδ ^ 2 + 2 * κδ / (T'.pl.base.N0 * g.r₀)) ∧
    ∀ s ∈ Icc 0 t', X s ≤ Kψ * ρ * (4 / g.r₀) +
                ΩB * (2 * ρ / g.r₀ + κδ ^ 2 + 2 * κδ / (T'.pl.base.N0 * g.r₀)) := by
  have hr := g.r₀_pos
  have hN0 : 0 < T'.pl.base.N0 := T'.pl.base.N0_pos
  refine ⟨by positivity, fun s hs ↦ (hD s hs).trans ?_⟩
  have hcoord : ∀ x : R2, |x 1| ≤ ‖x‖ := fun x ↦ by
    have h := PiLp.norm_apply_le x 1
    rwa [Real.norm_eq_abs] at h
  have hrad : ∀ x : R2, g.rad x = g.r₀ + x 1 := fun x ↦ rfl
  rw [hrad, hrad]
  exact base_alongRun_ring_s_ba_1_aux_epsD_arith g.r₀ T'.pl.base.N0 ρ κδ ((T'.node 1 s) 1)
      ((T'.xc s) 1) ‖T'.nodeRel 1 s‖
    (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.nodeRel 1 s) + cOff s)) (deriv T'.pl.ψ s)
      (T'.pl.Om0 s) Kψ
    ΩB hr hN0 hρ (by linarith [g.R₀_le])
    ((hcoord _).trans (hn1 s hs)) ((hcoord _).trans (hxc s hs)) (norm_nonneg _) (hrel s hs)
      (hphase s hs) (hψK s hs) (hOm0 s hs)

/-- `(A τ + B) u ≤ (A T + B) T` for `0 ≤ u ≤ τ ≤ T` and `A, B ≥ 0`. -/
theorem base_alongRun_ring_s_unq_3_aux_monoT (A B u τ T : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (huτ : u ≤ τ) (hτ : τ ≤ T) :
    (A * τ + B) * u ≤ (A * T + B) * T := by
  have h1 : A * τ + B ≤ A * T + B := by nlinarith
  have h2 : 0 ≤ A * T + B := by nlinarith
  calc (A * τ + B) * u ≤ (A * T + B) * u := mul_le_mul_of_nonneg_right h1 hu
    _ ≤ (A * T + B) * T := mul_le_mul_of_nonneg_left (huτ.trans hτ) h2

end EulerBlowup.Ring.Tower
