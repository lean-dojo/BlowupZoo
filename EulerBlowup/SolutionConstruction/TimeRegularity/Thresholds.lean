/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode

public import EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds.Record
public import EulerBlowup.Evolution.PDE.BackgroundRows.Propagators
public import EulerBlowup.StageStep.StepRecordsR.KinRecords

/-!
# The design thresholds

The threshold estimates and raw bounds that `ringDesignExists` uses: the numerical steps
`ringDesignExists_thrNcr_aux`, `ringDesignExists_thrSt_aux`, `ringDesignExists_thrLin_aux` and the
like, and the raw threshold bounds checked for every tower above `NStar`
(`ringDesignExists_raws_aux`). The record `TimeRegR` and the threshold lemma for coefficient rows
are in `EulerBlowup.SolutionConstruction.TimeRegularity.Thresholds.Record`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- Numerical step of `ringDesignExists`: `c L^c (3.4 σ N^(-1+4β) + …)` is at most
`N^(-3β/2) Pe σ N^(-1/2)` when `6 (|c| + 1) L^(|c|+m) ≤ N^(1/4)`. -/
private theorem ringDesignExists_thrNcr_aux (N σ c Pe β L m : ℝ) (hN1 : 1 ≤ N)
    (hσ : 1 ≤ σ) (hPe : 1 ≤ Pe)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hL1 : 1 ≤ L) (hm : 0 ≤ m)
    (hthr : 6 * (|c| + 1) * L ^ (|c| + m) ≤ N ^ (1 / 4 : ℝ)) :
    c * L ^ c * (3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤
      N ^ (-(3 * β / 2)) * Pe * σ * N ^ (-(1 / 2 : ℝ)) :=
  mul_rpow_row_le_of_rpow_threshold N σ c Pe β L m _ _ hN1 hσ hPe hβ hL1 hm (by linarith) hthr

/-- Numerical step of `ringDesignExists`: `c L^c (3.4 σ N^(-1+4β) + …)` is at most
`N^(-3β/2) Pe N^(-(1-6β)) σ` when `6 (|c| + 1) L^(|c|+m) ≤ N^(β/2)`. -/
private theorem ringDesignExists_thrNnr_aux (N σ c Pe β L m : ℝ) (hN1 : 1 ≤ N)
    (hσ : 1 ≤ σ) (hPe : 1 ≤ Pe)
    (hβ : 0 < β) (hL1 : 1 ≤ L) (hm : 0 ≤ m)
    (hthr : 6 * (|c| + 1) * L ^ (|c| + m) ≤ N ^ (β / 2)) :
    c * L ^ c * (3.4 * σ * N ^ (-1 + 4 * β) +
      N ^ β * L ^ m * (N ^ (-1 + 2 * β) + N ^ (-1 + 9 / 4 * β))) ≤
      N ^ (-(3 * β / 2)) * Pe * N ^ (-(1 - 6 * β)) * σ :=
  (mul_rpow_row_le_of_rpow_threshold N σ c Pe β L m _ (-(1 - 6 * β)) hN1 hσ hPe hβ hL1 hm
    (by linarith) hthr).trans_eq (by ring)

/-- Numerical step of `ringDesignExists`: two error rates times `τ (10/ψ)` stay below `1/2` and
`1/16`. -/
private theorem ringDesignExists_thrSt_aux (N β Gn Gr Ge σ ψ ρ τ LO LI : ℝ) (hN1 : 1 ≤ N)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hGn1 : 1 ≤ Gn) (hGr1 : 1 ≤ Gr) (hGrn : Gr ≤ Gn)
    (hGe : Ge ≤ N ^ (β / 4)) (hd : 1e13 * Gn ^ 4 ≤ N ^ (β / 4)) (hσ : 1 ≤ σ) (hψ : 0 < ψ)
    (hρ : ρ ≤ 364.8 * N ^ β / ψ) (hψG : 10 / ψ ≤ Gn) (hτ : 0 ≤ τ) (hστ : σ * τ ≤ 1.2 * Real.sqrt ρ)
    (hLO0 : 0 ≤ LO) (hLO : LO ≤ 4) (hLI0 : 0 ≤ LI) (hLI : LI ≤ 12 * (N ^ (β / 2) * Gn)) :
    (N ^ (-(3 * β / 2)) * Ge * σ + 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β)) * τ * (10 / ψ) ≤ 1 / 2 ∧
    (2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * σ + 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β)) * τ *
      (1 + LO + LI) * (10 / ψ) ≤ 1 / 16 := by
  have hN : 0 < N := by linarith
  have hb : 0 < N ^ β := Real.rpow_pos_of_pos hN _
  have ha : 0 < N ^ (-(3 * β / 2)) := Real.rpow_pos_of_pos hN _
  have hh : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hN _
  have hγ0 : 0 < 10 / ψ := by positivity
  have hh1 : 1 ≤ N ^ (β / 2) := Real.one_le_rpow hN1 (by positivity)
  have hp1 : N ^ (-(3 * β / 2)) * N ^ β * N ^ (β / 4) * N ^ (β / 4) = 1 := by cas
  have hp2 : N ^ (-2 + 9 / 4 * β) * N ^ β * N ^ (β / 2) ≤ 1 := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hp3 : N ^ (β / 4) * N ^ (β / 4) = N ^ (β / 2) := by cas
  have hp4 : N ^ (-(1 - 6 * β) - 5 / 4 * β) * N ^ β * N ^ (β / 2) * N ^ (β / 4) ≤ 1 := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hp5 : N ^ (-2 + 9 / 4 * β) * N ^ β * N ^ (β / 2) * N ^ (β / 2) ≤ 1 := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN, ← Real.rpow_add hN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hM : 364.8 * N ^ β / ψ ≤ 36.48 * N ^ β * Gn := by
    have e : 364.8 * N ^ β / ψ = 36.48 * N ^ β * (10 / ψ) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hψG (by positivity)
  have hM1 : 1 ≤ 36.48 * N ^ β * Gn := by
    linarith [mul_le_mul (Real.one_le_rpow hN1 hβ.le) hGn1 zero_le_one hb.le]
  have hsq : Real.sqrt ρ ≤ 36.48 * N ^ β * Gn := by
    rw [Real.sqrt_le_iff]; constructor
    · linarith
    · linarith [hρ.trans hM, le_self_pow₀ hM1 two_ne_zero]
  have hστ' : σ * τ ≤ 43.776 * N ^ β * Gn := hστ.trans (by linarith)
  have hτ' : τ ≤ 43.776 * N ^ β * Gn := (le_mul_of_one_le_left hτ hσ).trans hστ'
  have u1 : σ * τ * (10 / ψ) ≤ 43.776 * N ^ β * Gn ^ 2 := by
    have := mul_le_mul hστ' hψG hγ0.le (by positivity); linarith [this]
  have u2 : τ * (10 / ψ) ≤ 43.776 * N ^ β * Gn ^ 2 := by
    have := mul_le_mul hτ' hψG hγ0.le (by positivity); linarith [this]
  have u3 : 1 + LO + LI ≤ 17 * (N ^ (β / 2) * Gn) := by
    have : 1 ≤ N ^ (β / 2) * Gn := by linarith [mul_le_mul hh1 hGn1 zero_le_one hh.le]
    linarith
  have hG2 : Gn ^ 2 ≤ 1e-13 * N ^ (β / 4) := by
    have : Gn ^ 2 ≤ Gn ^ 4 := pow_le_pow_right₀ hGn1 (by norm_num); linarith
  have hG3 : Gn ^ 3 ≤ 1e-13 * N ^ (β / 4) := by
    have : Gn ^ 3 ≤ Gn ^ 4 := pow_le_pow_right₀ hGn1 (by norm_num); linarith
  have hG8 : Gn ^ 8 ≤ 1e-26 * N ^ (β / 2) := by
    have h8 : Gn ^ 8 ≤ (1e-13 * N ^ (β / 4)) ^ 2 := by
      rw [show Gn ^ 8 = (Gn ^ 4) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e : (1e-13 * N ^ (β / 4)) ^ 2 = 1e-26 * N ^ (β / 2) := by rw [mul_pow, ← hp3]; ring
    linarith
  have hG5 : Gn ^ 5 ≤ 1e-26 * N ^ (β / 2) :=
    (pow_le_pow_right₀ hGn1 (by norm_num : 5 ≤ 8)).trans hG8
  have hG6 : Gn ^ 6 ≤ 1e-26 * N ^ (β / 2) :=
    (pow_le_pow_right₀ hGn1 (by norm_num : 6 ≤ 8)).trans hG8
  have hGr3 : Gr ^ 3 ≤ Gn ^ 3 := pow_le_pow_left₀ (by linarith) hGrn 3
  have T1 : N ^ (-(3 * β / 2)) * Ge * (σ * τ * (10 / ψ)) ≤ 4.3776e-12 := by
    have h1 : N ^ (-(3 * β / 2)) * Ge * (σ * τ * (10 / ψ)) ≤
        N ^ (-(3 * β / 2)) * N ^ (β / 4) * (43.776 * N ^ β * Gn ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hGe ha.le) u1 (by positivity) (by positivity)
    have h2 : N ^ (-(3 * β / 2)) * N ^ (β / 4) * (43.776 * N ^ β * Gn ^ 2) ≤
        N ^ (-(3 * β / 2)) * N ^ (β / 4) * (43.776 * N ^ β * (1e-13 * N ^ (β / 4))) := by gcongr
    have h3 : N ^ (-(3 * β / 2)) * N ^ (β / 4) * (43.776 * N ^ β * (1e-13 * N ^ (β / 4))) =
        4.3776e-12 * (N ^ (-(3 * β / 2)) * N ^ β * N ^ (β / 4) * N ^ (β / 4)) := by ring
    rw [hp1] at h3; linarith
  have T2 : 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) * (τ * (10 / ψ)) ≤ 7.1e-24 := by
    have h1 : 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) * (τ * (10 / ψ)) ≤
        16 * Gn ^ 3 * N ^ (-2 + 9 / 4 * β) * (43.776 * N ^ β * Gn ^ 2) := by
      gcongr
    have h3 : 700.416 * Gn ^ 5 * (N ^ (-2 + 9 / 4 * β) * N ^ β) ≤
        700.416 * (1e-26 * N ^ (β / 2)) * (N ^ (-2 + 9 / 4 * β) * N ^ β) := by
      gcongr
    linarith
  have T3 : 2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * (σ * τ * (10 / ψ)) * (1 + LO + LI) ≤ 1.5e-10 := by
    have h1 : 2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * (σ * τ * (10 / ψ)) * (1 + LO + LI) ≤
        2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * (43.776 * N ^ β * Gn ^ 2) *
          (17 * (N ^ (β / 2) * Gn)) := by gcongr
    have h3 : 1488.384 * Gn ^ 3 * (N ^ (-(1 - 6 * β) - 5 / 4 * β) * N ^ β * N ^ (β / 2)) ≤
        1488.384 * (1e-13 * N ^ (β / 4)) *
          (N ^ (-(1 - 6 * β) - 5 / 4 * β) * N ^ β * N ^ (β / 2)) := by gcongr
    linarith
  have T4 : 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) * (τ * (10 / ψ)) * (1 + LO + LI) ≤ 1.2e-22 := by
    have h1 : 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) * (τ * (10 / ψ)) * (1 + LO + LI) ≤
        16 * Gn ^ 3 * N ^ (-2 + 9 / 4 * β) * (43.776 * N ^ β * Gn ^ 2) *
          (17 * (N ^ (β / 2) * Gn)) := by gcongr
    have h3 : 11907.072 * Gn ^ 6 * (N ^ (-2 + 9 / 4 * β) * N ^ β * N ^ (β / 2)) ≤
        11907.072 * (1e-26 * N ^ (β / 2)) *
          (N ^ (-2 + 9 / 4 * β) * N ^ β * N ^ (β / 2)) := by gcongr
    linarith
  constructor
  · have e : (N ^ (-(3 * β / 2)) * Ge * σ + 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β)) * τ * (10 / ψ) =
        N ^ (-(3 * β / 2)) * Ge * (σ * τ * (10 / ψ)) + 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) *
          (τ * (10 / ψ)) := by ring
    rw [e]; linarith
  · have e : (2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * σ + 16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β)) * τ *
        (1 + LO + LI) * (10 / ψ) =
        2 * N ^ (-(1 - 6 * β) - 5 / 4 * β) * (σ * τ * (10 / ψ)) * (1 + LO + LI) +
        16 * Gr ^ 3 * N ^ (-2 + 9 / 4 * β) * (τ * (10 / ψ)) * (1 + LO + LI) := by ring
    rw [e]; linarith

/-- Numerical step of `ringDesignExists`: three error terms with `(log N)^6 N^(3β/4)` are at most
`10⁻¹²`. -/
private theorem ringDesignExists_muThr4_aux (N β G Gr Y : ℝ) (hN1 : 1 ≤ N) (hβ' : β ≤ 1 / 80)
    (hl1 : 1 ≤ Real.log N) (hlP : Real.log N ≤ G) (hsm : N ^ (-2 + 2 * β) * G * Real.log N ≤ 1e-13)
    (hG4 : 1e13 * G ^ 4 ≤ N ^ (β / 4)) (hGr0 : 0 ≤ Gr) (hGrG : Gr ≤ G)
    (hY : Y ≤ 0 ∨ Y ≤ 1e-5 * N ^ β) :
    Real.log N ^ 6 * N ^ (3 / 4 * β) * (Y * N ^ (-2 + 11 / 4 * β)) ≤ 1e-12 ∧
    Real.log N ^ 6 * N ^ (3 / 4 * β) *
      ((Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G)) ≤ 1e-12 ∧
    Real.log N ^ 6 * N ^ (3 / 4 * β) * (N ^ (-4 + 4 * β) * G ^ 3) ≤ 1e-12 := by
  have hNp : 0 < N := by linarith
  set L := Real.log N
  have hG1 : 1 ≤ G := hl1.trans hlP
  have hG0 : 0 ≤ G := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hrp0 : ∀ a : ℝ, 0 ≤ N ^ a := fun a ↦ Real.rpow_nonneg hNp.le a
  have hX : N ^ (-2 + 2 * β) * G ≤ 1e-13 :=
    (le_mul_of_one_le_right (mul_nonneg (hrp0 _) hG0) hl1).trans hsm
  have hG8 : G ^ 8 ≤ 1e-26 * N ^ (β / 2) := by
    have h1 : G ^ 4 ≤ 1e-13 * N ^ (β / 4) := by linarith
    have h2 : G ^ 8 = (G ^ 4) ^ 2 := by ring
    have h3 : (1e-13 * N ^ (β / 4)) ^ 2 = 1e-26 * N ^ (β / 2) := by
      have e2 : β / 4 * ((2 : ℕ):ℝ) = β / 2 := by push_cast; ring
      rw [mul_pow, ← Real.rpow_mul_natCast hNp.le, e2]; norm_num
    rw [h2, ← h3]; exact pow_le_pow_left₀ (by positivity) h1 2
  have hL8 : L ^ 6 ≤ 1e-26 * N ^ (β / 2) := by
    have h1 : L ^ 6 ≤ L ^ 8 := pow_le_pow_right₀ hl1 (by norm_num)
    have h2 : L ^ 8 ≤ G ^ 8 := pow_le_pow_left₀ hL0 hlP 8
    linarith
  have hW : L ^ 6 * N ^ (3 / 4 * β) ≤ 1e-26 * N ^ (5 / 4 * β) := by
    have e : 1e-26 * N ^ (5 / 4 * β) = (1e-26 * N ^ (β / 2)) * N ^ (3 / 4 * β) := by
      rw [mul_assoc, ← Real.rpow_add hNp]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right hL8 (hrp0 _)
  have hW0 : 0 ≤ L ^ 6 * N ^ (3 / 4 * β) := mul_nonneg (pow_nonneg hL0 6) (hrp0 _)
  refine ⟨?_, ?_, ?_⟩
  · rcases le_or_gt Y 0 with hYle | hYpos
    · have : L ^ 6 * N ^ (3 / 4 * β) * (Y * N ^ (-2 + 11 / 4 * β)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hW0 (mul_nonpos_of_nonpos_of_nonneg hYle (hrp0 _))
      linarith
    have hY5 := hY.resolve_left hYpos.not_ge
    have hexp : N ^ (5 / 4 * β) * (N ^ β * N ^ (-2 + 11 / 4 * β)) ≤ 1 := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    calc L ^ 6 * N ^ (3 / 4 * β) * (Y * N ^ (-2 + 11 / 4 * β))
        ≤ (1e-26 * N ^ (5 / 4 * β)) * (Y * N ^ (-2 + 11 / 4 * β)) :=
          mul_le_mul_of_nonneg_right hW (mul_nonneg hYpos.le (hrp0 _))
      _ ≤ (1e-26 * N ^ (5 / 4 * β)) * ((1e-5 * N ^ β) * N ^ (-2 + 11 / 4 * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY5 (hrp0 _)) (by positivity)
      _ = 1e-31 * (N ^ (5 / 4 * β) * (N ^ β * N ^ (-2 + 11 / 4 * β))) := by ring
      _ ≤ 1e-31 * 1 := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ 1e-12 := by norm_num
  · have hGr4 : Gr ^ 4 ≤ G ^ 4 := pow_le_pow_left₀ hGr0 hGrG 4
    have hG4' : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ hG1
    have hG2' : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
    have hG1' : G ≤ G ^ 4 := le_self_pow₀ hG1 (by norm_num)
    have hc8 : Gr ^ 4 + 4 * Gr ^ 2 + G + 2 ≤ 8 * G ^ 4 := by
      have h2 : Gr ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hGr0 hGrG 2
      linarith
    have hG5 : G ^ 5 ≤ 1e-26 * N ^ (β / 2) :=
      (pow_le_pow_right₀ hG1 (by norm_num : 5 ≤ 8)).trans hG8
    have hexp : N ^ (5 / 4 * β) * (N ^ (-2 + 2 * β) * N ^ (β / 2)) ≤ 1 := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hin : (Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G) ≤
        8e-26 * (N ^ (-2 + 2 * β) * N ^ (β / 2)) :=
      calc (Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G)
          ≤ 8 * G ^ 4 * (N ^ (-2 + 2 * β) * G) :=
            mul_le_mul_of_nonneg_right hc8 (mul_nonneg (hrp0 _) hG0)
        _ = 8 * (N ^ (-2 + 2 * β) * G ^ 5) := by ring
        _ ≤ 8 * (N ^ (-2 + 2 * β) * (1e-26 * N ^ (β / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG5 (hrp0 _)) (by norm_num)
        _ = 8e-26 * (N ^ (-2 + 2 * β) * N ^ (β / 2)) := by ring
    have hin0 : 0 ≤ (Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G) := by positivity
    calc L ^ 6 * N ^ (3 / 4 * β) * ((Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G))
        ≤ (1e-26 * N ^ (5 / 4 * β)) * (8e-26 * (N ^ (-2 + 2 * β) * N ^ (β / 2))) :=
          mul_le_mul hW hin hin0 (by positivity)
      _ = 8e-52 * (N ^ (5 / 4 * β) * (N ^ (-2 + 2 * β) * N ^ (β / 2))) := by ring
      _ ≤ 8e-52 * 1 := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ 1e-12 := by norm_num
  · have e : N ^ (-4 + 4 * β) = N ^ (-2 + 2 * β) * N ^ (-2 + 2 * β) := by
      rw [← Real.rpow_add hNp]; ring_nf
    have hG3 : G ^ 3 ≤ 1e-26 * N ^ (β / 2) :=
      (pow_le_pow_right₀ hG1 (by norm_num : 3 ≤ 8)).trans hG8
    have hin : N ^ (-4 + 4 * β) * G ^ 3 ≤ N ^ (-2 + 2 * β) * (1e-13 * (1e-26 * N ^ (β / 2))) := by
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hrp0 _)
      calc N ^ (-2 + 2 * β) * G ^ 3 ≤
            N ^ (-2 + 2 * β) * (1e-26 * N ^ (β / 2)) := mul_le_mul_of_nonneg_left hG3 (hrp0 _)
        _ ≤ 1e-13 * (1e-26 * N ^ (β / 2)) := by
            have hXle : N ^ (-2 + 2 * β) ≤ 1e-13 := by
              have h1 : N ^ (-2 + 2 * β) ≤ N ^ (-2 + 2 * β) * G :=
                le_mul_of_one_le_right (hrp0 _) hG1
              exact h1.trans hX
            exact mul_le_mul_of_nonneg_right hXle (by positivity)
    have hexp : N ^ (5 / 4 * β) * (N ^ (-2 + 2 * β) * N ^ (β / 2)) ≤ 1 := by
      rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    calc L ^ 6 * N ^ (3 / 4 * β) * (N ^ (-4 + 4 * β) * G ^ 3)
        ≤ (1e-26 * N ^ (5 / 4 * β)) * (N ^ (-2 + 2 * β) * (1e-13 * (1e-26 * N ^ (β / 2)))) :=
          mul_le_mul hW hin (mul_nonneg (hrp0 _) (pow_nonneg hG0 3)) (by positivity)
      _ = 1e-65 * (N ^ (5 / 4 * β) * (N ^ (-2 + 2 * β) * N ^ (β / 2))) := by ring
      _ ≤ 1e-65 * 1 := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ 1e-12 := by norm_num

set_option maxHeartbeats 1600000 in
-- 370315 heartbeats: 36 `linarith`, 17 `positivity`, 5 `grind`; 207-line proof, 11-line statement
/-- Numerical step of `ringDesignExists`: an error sum times `2 + 3 (e (1 + 6.7 σ₁ + …) + 10⁻⁷)` is
at most `2·10⁻³`. -/
private theorem ringDesignExists_thrLin_aux (N β G Gε L N2 β2 G2 σ1 σ2 ψ ρ e d r : ℝ)
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hL1 : 1 ≤ L) (hLG : L ≤ G)
    (hGε0 : 0 ≤ Gε) (hGε : Gε ≤ N ^ (β / 4)) (hd4 : 1e13 * G ^ 4 ≤ N ^ (β / 4))
    (hN2 : 0 < N2) (hβ2' : β2 ≤ 1 / 80) (hG21 : 1 ≤ G2) (hd42 : 1e13 * G2 ^ 4 ≤ N2 ^ (β2 / 4))
    (hlad : N ^ 2 ≤ N2) (hσ1 : 0 ≤ σ1) (hσ2 : 1 ≤ σ2) (hρ : ρ ≤ 364.8 * N ^ β / ψ)
    (hψG : 10 / ψ ≤ G)
    (hσ12 : σ1 ≤ σ2 * Real.sqrt ρ) (he0 : 0 ≤ e) (he : e * σ2 ≤ 2.4)
    (hd : d ≤ (2.4 / σ2) * (60 / r) * (σ1 + G) * N ^ (-2 + 2 * β) * G ^ 2) (hrL : r⁻¹ ≤ L) :
    (e * (N ^ (-(3 * β / 2)) * Gε * σ1 +
      (max G 0 * (N ^ (-2 + 2 * β) * max G 0) + G2 * (N2 ^ (-2 + 2 * β2) * G2))) + d) *
      (2 + 3 * (e * (1 + 6.7 * σ1 + G2 ^ 2 * N2 ^ (-2 + 2 * β2)) + 1e-7)) ≤ 2e-3 := by
  have hN : 0 < N := by linarith
  have hG1 : 1 ≤ G := hL1.trans hLG
  have hG0 : 0 ≤ G := by linarith
  have hG20 : 0 ≤ G2 := by linarith
  rw [max_eq_left hG0]
  have hX0 : 0 ≤ N ^ (-2 + 2 * β) := Real.rpow_nonneg hN.le _
  have hX20 : 0 ≤ N2 ^ (-2 + 2 * β2) := Real.rpow_nonneg hN2.le _
  have hb : 0 < N ^ β := Real.rpow_pos_of_pos hN _
  have hc : 0 < N ^ (β / 4) := Real.rpow_pos_of_pos hN _
  have ha : 0 < N ^ (-(3 * β / 2)) := Real.rpow_pos_of_pos hN _
  have hU0 : 0 < N ^ (-2 + 9 / 4 * β) := Real.rpow_pos_of_pos hN _
  have hq0 : 0 < N ^ (-(β / 4)) := Real.rpow_pos_of_pos hN _
  have he24 : e ≤ 2.4 := (le_mul_of_one_le_right he0 hσ2).trans he
  have hsq0 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  set v := 2.4 * Real.sqrt ρ with hv
  have hv0 : 0 ≤ v := by positivity
  have hev : e * σ1 ≤ v := by
    calc e * σ1 ≤ e * (σ2 * Real.sqrt ρ) := mul_le_mul_of_nonneg_left hσ12 he0
      _ = (e * σ2) * Real.sqrt ρ := by ring
      _ ≤ 2.4 * Real.sqrt ρ := mul_le_mul_of_nonneg_right he hsq0
  have hσ2pos : 0 < σ2 := by linarith
  have hqv : 2.4 / σ2 * σ1 ≤ v := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ2pos, hv]
    calc 2.4 * σ1 ≤ 2.4 * (σ2 * Real.sqrt ρ) := by linarith
      _ = 2.4 * Real.sqrt ρ * σ2 := by ring
  have hM : 364.8 * N ^ β / ψ ≤ 36.48 * N ^ β * G := by
    have e1 : 364.8 * N ^ β / ψ = 36.48 * N ^ β * (10 / ψ) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left hψG (by positivity)
  have hρM : ρ ≤ 36.48 * N ^ β * G := hρ.trans hM
  have hsq2 : Real.sqrt ρ ^ 2 ≤ 36.48 * N ^ β * G := by
    rcases le_or_gt 0 ρ with h0 | h0
    · rw [Real.sq_sqrt h0]; exact hρM
    · rw [Real.sqrt_eq_zero'.2 h0.le]; norm_num; positivity
  have hv2 : v ^ 2 ≤ 210.1248 * (N ^ β * G) := by
    rw [hv]
    nlinarith only [hsq2]
  have hvle : v ≤ 1 + v ^ 2 := by linarith [sq_nonneg (v - 1), sq_nonneg v]
  have hG4 : 1 ≤ G ^ 4 := one_le_pow₀ hG1
  have hc13 : 1e13 ≤ N ^ (β / 4) := by linarith
  have hqinv : N ^ (-(β / 4)) = (N ^ (β / 4))⁻¹ := Real.rpow_neg hN.le _
  have hq13 : N ^ (-(β / 4)) ≤ 1e-13 := by
    rw [hqinv, inv_le_comm₀ hc (by norm_num)]; linarith
  have hqG : N ^ (-(β / 4)) * G ≤ 1e-13 := by
    rw [hqinv, inv_mul_le_iff₀ hc]
    have : G ≤ G ^ 4 := by calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
    linarith
  have hXc : N ^ (-2 + 2 * β) * N ^ (β / 4) = N ^ (-2 + 9 / 4 * β) := by
    rw [← Real.rpow_add hN]; ring_nf
  have hU1 : N ^ (-2 + 9 / 4 * β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hUV : N ^ (-2 + 9 / 4 * β) * (N ^ β * G) ≤ 1 := by
    have h1 : N ^ (-2 + 9 / 4 * β) * (N ^ β * G) ≤
        N ^ (-2 + 9 / 4 * β) * (N ^ β * N ^ (β / 4)) := by
      have hGc : G ≤ N ^ (β / 4) := by
        have h4 : G ≤ G ^ 4 := le_self_pow₀ hG1 (by norm_num)
        have h5 : 0 ≤ G ^ 4 := pow_nonneg hG0 4
        linarith
      gcongr
    have h2 : N ^ (-2 + 9 / 4 * β) * (N ^ β * N ^ (β / 4)) ≤ 1 := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    linarith
  have ha5 : N ^ (-(3 * β / 2)) * Gε ≤ N ^ (-(β / 4)) := by
    calc N ^ (-(3 * β / 2)) * Gε ≤
          N ^ (-(3 * β / 2)) * N ^ (β / 4) := mul_le_mul_of_nonneg_left hGε ha.le
      _ = N ^ (-(5 * β / 4)) := by rw [← Real.rpow_add hN]; ring_nf
      _ ≤ N ^ (-(β / 4)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have ha5V : N ^ (-(3 * β / 2)) * Gε * (N ^ β * G) ≤ 1e-13 := by
    have h1 : N ^ (-(3 * β / 2)) * Gε * (N ^ β * G) ≤
        N ^ (-(3 * β / 2)) * N ^ (β / 4) * (N ^ β * G) := by gcongr
    have h2 : N ^ (-(3 * β / 2)) * N ^ (β / 4) * (N ^ β * G) =
        (N ^ (-(3 * β / 2)) * N ^ (β / 4) * N ^ β) * G := by ring
    have h3 : N ^ (-(3 * β / 2)) * N ^ (β / 4) * N ^ β = N ^ (-(β / 4)) := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]; ring_nf
    rw [h2, h3] at h1; linarith
  have hXG4 : N ^ (-2 + 2 * β) * G ^ 4 ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) := by
    have : N ^ (-2 + 2 * β) * G ^ 4 ≤ N ^ (-2 + 2 * β) * (1e-13 * N ^ (β / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) hX0
    rw [← hXc]; linarith
  have hG23 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG34 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
  have hXG2 : N ^ (-2 + 2 * β) * G ^ 2 ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) :=
    (mul_le_mul_of_nonneg_left (hG23.trans hG34) hX0).trans hXG4
  have hXG3 : N ^ (-2 + 2 * β) * G ^ 3 ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) :=
    (mul_le_mul_of_nonneg_left hG34 hX0).trans hXG4
  have hLXG2 : L * N ^ (-2 + 2 * β) * G ^ 2 ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) := by
    have h1 : L * N ^ (-2 + 2 * β) * G ^ 2 ≤ G * N ^ (-2 + 2 * β) * G ^ 2 := by gcongr
    have h2 : G * N ^ (-2 + 2 * β) * G ^ 2 = N ^ (-2 + 2 * β) * G ^ 3 := by ring
    linarith [hXG3]
  have hLXG3 : L * N ^ (-2 + 2 * β) * G ^ 3 ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) := by
    have h1 : L * N ^ (-2 + 2 * β) * G ^ 3 ≤ G * N ^ (-2 + 2 * β) * G ^ 3 := by gcongr
    have h2 : G * N ^ (-2 + 2 * β) * G ^ 3 = N ^ (-2 + 2 * β) * G ^ 4 := by ring
    linarith [hXG4]
  have hN21 : 1 ≤ N2 := (one_le_pow₀ hN1).trans hlad
  have hY : G2 ^ 2 * N2 ^ (-2 + 2 * β2) ≤ 1e-13 * N ^ (-2 + 9 / 4 * β) := by
    have h1 : G2 ^ 2 ≤ G2 ^ 4 := pow_le_pow_right₀ hG21 (by norm_num)
    have h2 : G2 ^ 2 * N2 ^ (-2 + 2 * β2) ≤ 1e-13 * (N2 ^ (-2 + 2 * β2) * N2 ^ (β2 / 4)) := by
      have h21 : G2 ^ 2 * N2 ^ (-2 + 2 * β2) ≤ G2 ^ 4 * N2 ^ (-2 + 2 * β2) :=
        mul_le_mul_of_nonneg_right h1 hX20
      have h22 : G2 ^ 4 * N2 ^ (-2 + 2 * β2) ≤ (1e-13 * N2 ^ (β2 / 4)) * N2 ^ (-2 + 2 * β2) :=
        mul_le_mul_of_nonneg_right (by linarith) hX20
      linarith [show (1e-13 * N2 ^ (β2 / 4)) * N2 ^ (-2 + 2 * β2) =
          1e-13 * (N2 ^ (-2 + 2 * β2) * N2 ^ (β2 / 4)) by ring]
    have h3 : N2 ^ (-2 + 2 * β2) * N2 ^ (β2 / 4) ≤ N2 ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hN2]; exact Real.rpow_le_rpow_of_exponent_le hN21 (by linarith)
    have h4 : N2 ^ (-(1 : ℝ)) ≤ N ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hN2.le, Real.rpow_neg hN.le, Real.rpow_one, Real.rpow_two]
      exact inv_anti₀ (by positivity) hlad
    have h5 : N ^ (-(2 : ℝ)) ≤ N ^ (-2 + 9 / 4 * β) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith [mul_le_mul_of_nonneg_left ((h3.trans h4).trans h5) (by norm_num : (0 : ℝ) ≤ 1e-13)]
  have hY' : G2 * (N2 ^ (-2 + 2 * β2) * G2) = G2 ^ 2 * N2 ^ (-2 + 2 * β2) := by ring
  set U := N ^ (-2 + 9 / 4 * β) with hU
  set A := 2.4 * (N ^ (-2 + 2 * β) * G ^ 2) + 2.4 * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) +
      144 * (L * N ^ (-2 + 2 * β) * G ^ 3) with hA
  set B := N ^ (-(3 * β / 2)) * Gε + 60 * (L * N ^ (-2 + 2 * β) * G ^ 2) with hB
  set C := 9.2000003 + 7.2 * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) with hC
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hd' : d ≤ 60 * (L * N ^ (-2 + 2 * β) * G ^ 2) * v +
      144 * (L * N ^ (-2 + 2 * β) * G ^ 3) := by
    have h1 : (2.4 / σ2) * (60 / r) * (σ1 + G) * N ^ (-2 + 2 * β) * G ^ 2 =
        (60 * r⁻¹) * (N ^ (-2 + 2 * β) * G ^ 2) * (2.4 / σ2 * σ1 + 2.4 / σ2 * G) := by ring
    have hq2 : 2.4 / σ2 * G ≤ 2.4 * G := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hσ2pos]; exact le_mul_of_one_le_right (by positivity) hσ2
    have h2 : (60 * r⁻¹) * (N ^ (-2 + 2 * β) * G ^ 2) * (2.4 / σ2 * σ1 + 2.4 / σ2 * G) ≤
        (60 * L) * (N ^ (-2 + 2 * β) * G ^ 2) * (v + 2.4 * G) := by
      gcongr
    rw [h1] at hd
    have h3 : (60 * L) * (N ^ (-2 + 2 * β) * G ^ 2) * (v + 2.4 * G) =
        60 * (L * N ^ (-2 + 2 * β) * G ^ 2) * v + 144 * (L * N ^ (-2 + 2 * β) * G ^ 3) := by ring
    linarith
  have hF :
      e * (N ^ (-(3 * β / 2)) * Gε * σ1 +
        (G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2))) + d ≤ A + B * v := by
    have h1 : e * (N ^ (-(3 * β / 2)) * Gε * σ1) = (N ^ (-(3 * β / 2)) * Gε) * (e * σ1) := by ring
    have h2 : (N ^ (-(3 * β / 2)) * Gε) * (e * σ1) ≤ (N ^ (-(3 * β / 2)) * Gε) * v :=
      mul_le_mul_of_nonneg_left hev (by positivity)
    have h3 : e * (G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2)) ≤
        2.4 * (N ^ (-2 + 2 * β) * G ^ 2) + 2.4 * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) := by
      have h := mul_le_mul_of_nonneg_right he24
        (show 0 ≤ G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2) by positivity)
      linarith
    have e0 :
        e * (N ^ (-(3 * β / 2)) * Gε * σ1 +
          (G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2))) =
        e * (N ^ (-(3 * β / 2)) * Gε * σ1) +
          e * (G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2)) := by ring
    have eAB : A + B * v = 2.4 * (N ^ (-2 + 2 * β) * G ^ 2) + 2.4 * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) +
        144 * (L * N ^ (-2 + 2 * β) * G ^ 3) +
          (N ^ (-(3 * β / 2)) * Gε * v + 60 * (L * N ^ (-2 + 2 * β) * G ^ 2) * v) := by
      ring
    rw [e0, h1, eAB]
    linarith
  have hS : 2 + 3 * (e * (1 + 6.7 * σ1 + G2 ^ 2 * N2 ^ (-2 + 2 * β2)) + 1e-7) ≤ C + 20.1 * v := by
    have e0 : e * (1 + 6.7 * σ1 + G2 ^ 2 * N2 ^ (-2 + 2 * β2)) = e + 6.7 * (e * σ1) +
        e * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) := by ring
    rw [e0, hC]
    have h1 : e * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) ≤ 2.4 * (G2 ^ 2 * N2 ^ (-2 + 2 * β2)) :=
      mul_le_mul_of_nonneg_right he24 (by positivity)
    linarith
  have hS0 : 0 ≤ 2 + 3 * (e * (1 + 6.7 * σ1 + G2 ^ 2 * N2 ^ (-2 + 2 * β2)) + 1e-7) := by positivity
  have hFS :
      (e * (N ^ (-(3 * β / 2)) * Gε * σ1 +
        (G * (N ^ (-2 + 2 * β) * G) + G2 * (N2 ^ (-2 + 2 * β2) * G2))) + d) *
      (2 + 3 * (e * (1 + 6.7 * σ1 + G2 ^ 2 * N2 ^ (-2 + 2 * β2)) + 1e-7)) ≤
        (A + B * v) * (C + 20.1 * v) :=
    mul_le_mul hF hS hS0 (by positivity)
  have hexp : (A + B * v) * (C + 20.1 * v) ≤ A * C + 20.1 * A + B * C +
      (20.1 * A + B * C + 20.1 * B) * v ^ 2 := by
    have e0 : (A + B * v) * (C + 20.1 * v) = A * C + (20.1 * A + B * C) * v +
        20.1 * B * v ^ 2 := by ring
    rw [e0]
    have h1 : (20.1 * A + B * C) * v ≤ (20.1 * A + B * C) * (1 + v ^ 2) :=
      mul_le_mul_of_nonneg_left hvle (by positivity)
    linarith
  have hAU : A ≤ 1.4904e-11 * U := by rw [hA, hU]; linarith
  have hC1 : C ≤ 9.21 := by
    rw [hC]
    linarith only [hY, hU1]
  have hB1 : B ≤ 1.0e-11 := by
    rw [hB]
    linarith only [ha5, hq13, hLXG2, hU1]
  have hA1 : A ≤ 1.4904e-11 := by have : U ≤ 1 := hU1; linarith [hAU]
  have hconst : A * C + 20.1 * A + B * C ≤ 6e-10 := by
    have h1 := mul_le_mul hA1 hC1 hC0 (by norm_num : (0 : ℝ) ≤ 1.4904e-11)
    have h2 := mul_le_mul hB1 hC1 hC0 (by norm_num : (0 : ℝ) ≤ 1.0e-11)
    linarith
  have hVG0 : 0 ≤ N ^ β * G := by positivity
  have hAV : A * (N ^ β * G) ≤ 1.4904e-11 := by
    have := mul_le_mul_of_nonneg_right hAU hVG0
    have h2 : 1.4904e-11 * U * (N ^ β * G) ≤ 1.4904e-11 * 1 := by
      calc
        1.4904e-11 * U * (N ^ β * G) = 1.4904e-11 * (U * (N ^ β * G)) := by ring
        _ ≤ 1.4904e-11 * 1 := mul_le_mul_of_nonneg_left hUV (by norm_num)
    linarith
  have hUb : U * N ^ β ≤ 1 := by
    rw [hU, ← Real.rpow_add hN]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hBV : B * (N ^ β * G) ≤ 6.1e-12 := by
    have e0 : B * (N ^ β * G) = N ^ (-(3 * β / 2)) * Gε * (N ^ β * G) +
        60 * ((L * N ^ (-2 + 2 * β) * G ^ 2 * G) * N ^ β) := by rw [hB]; ring
    have h1 : L * N ^ (-2 + 2 * β) * G ^ 2 * G ≤ 1e-13 * U := by grind
    have h2 : (L * N ^ (-2 + 2 * β) * G ^ 2 * G) * N ^ β ≤ 1e-13 * U * N ^ β :=
      mul_le_mul_of_nonneg_right h1 hb.le
    rw [e0]; linarith
  have hcoef0 : 0 ≤ 20.1 * A + B * C + 20.1 * B := by positivity
  have hv2' : (20.1 * A + B * C + 20.1 * B) * v ^ 2 ≤
      (20.1 * A + B * C + 20.1 * B) * (210.1248 * (N ^ β * G)) :=
    mul_le_mul_of_nonneg_left hv2 hcoef0
  have hCB : C * (B * (N ^ β * G)) ≤ 9.21 * 6.1e-12 := by
    have := mul_le_mul hC1 hBV (by positivity) (by norm_num : (0 : ℝ) ≤ 9.21); linarith
  calc _ ≤ (A + B * v) * (C + 20.1 * v) := hFS
    _ ≤ A * C + 20.1 * A + B * C + (20.1 * A + B * C + 20.1 * B) * v ^ 2 := hexp
    _ ≤ 6e-10 + 1.1e-7 := by linarith
    _ ≤ 2e-3 := by norm_num

/-- The single layer version of `ringDesignExists_thrLin_aux`. -/
private theorem ringDesignExists_thrLin1_aux (N β G Gε L s0 e d : ℝ)
    (hN1 : 1 ≤ N) (hβ : 0 < β) (hβ' : β ≤ 1 / 80) (hL1 : 1 ≤ L) (hLG : L ≤ G)
    (hGε0 : 0 ≤ Gε) (hGε : Gε ≤ N ^ (β / 4)) (hd4 : 1e13 * G ^ 4 ≤ N ^ (β / 4))
    (hs0 : 0 ≤ s0) (hs : s0 ≤ L) (he0 : 0 ≤ e) (he : e ≤ 2 * L)
    (hd : d ≤ 50 * N ^ (-2 + 2 * β) * G ^ 2 * L ^ 2) :
    (e * (N ^ (-2 + 2 * β) * Gε * s0 + G * (N ^ (-2 + 2 * β) * G)) + d) *
      (2 + 3 * (e * (1 + 6.7 * s0 + G ^ 2 * N ^ (-2 + 2 * β)) + 1e-7)) ≤ 2e-3 := by
  have hN : 0 < N := by linarith
  have hG1 : 1 ≤ G := hL1.trans hLG
  have hL0 : 0 ≤ L := by linarith
  set X := N ^ (-2 + 2 * β) with hX
  set c := N ^ (β / 4) with hc
  have hX0 : 0 ≤ X := Real.rpow_nonneg hN.le _
  have hXcc : X * c * c ≤ 1 := by
    rw [hX, hc, ← Real.rpow_add hN, ← Real.rpow_add hN]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hG4 : G ^ 4 ≤ 1e-13 * c := by linarith
  have hc1 : 1 ≤ c := by linarith [one_le_pow₀ (n := 4) hG1]
  have hXG2 : X * G ^ 2 ≤ 1e-13 := by
    have h1 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
    have h2 : X * G ^ 2 ≤ X * (1e-13 * c) := mul_le_mul_of_nonneg_left (h1.trans hG4) hX0
    linarith [mul_le_mul_of_nonneg_left hc1 (mul_nonneg hX0 (zero_le_one.trans hc1))]
  have hF : e * (X * Gε * s0 + G * (X * G)) + d ≤ 2 * X * G ^ 2 * c + 52 * X * G ^ 4 := by
    have h1 : X * Gε * s0 ≤ X * c * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left hGε hX0) (hs.trans hLG) hs0 (by positivity)
    have h2 : e * (X * Gε * s0 + G * (X * G)) ≤ (2 * G) * (X * c * G + G * (X * G)) :=
      mul_le_mul (he.trans (by linarith)) (by linarith) (by positivity) (by positivity)
    have h3 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hL0 hLG 2
    have h4 : d ≤ 50 * X * G ^ 2 * G ^ 2 :=
      hd.trans (by
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 50 * X * G ^ 2) (sub_nonneg.2 h3)])
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 (show 3 ≤ 4 by norm_num)) hX0]
  have hS : 2 + 3 * (e * (1 + 6.7 * s0 + G ^ 2 * X) + 1e-7) ≤ 49 * G ^ 2 := by
    have h1 : e * (1 + 6.7 * s0 + G ^ 2 * X) ≤ (2 * G) * (1 + 6.7 * G + 1e-13) := by
      apply mul_le_mul (he.trans (by linarith)) _ (by positivity) (by positivity)
      linarith
    linarith [le_self_pow₀ hG1 two_ne_zero, one_le_pow₀ (n := 2) hG1]
  have hS0 : 0 ≤ 2 + 3 * (e * (1 + 6.7 * s0 + G ^ 2 * X) + 1e-7) := by positivity
  have hFS := mul_le_mul hF hS hS0 (by positivity)
  have hG68 : G ^ 6 ≤ G ^ 8 := pow_le_pow_right₀ hG1 (by norm_num)
  have hG8 : G ^ 8 ≤ (1e-13 * c) ^ 2 := by
    rw [show G ^ 8 = (G ^ 4) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hG4 2
  have h1 : (2 * X * G ^ 2 * c + 52 * X * G ^ 4) * (49 * G ^ 2) = 98 * (X * G ^ 4) * c +
      2548 * (X * G ^ 6) := by ring
  have h2 : 98 * (X * G ^ 4) * c ≤ 98 * (X * (1e-13 * c)) * c := by gcongr
  have h3 : 2548 * (X * G ^ 6) ≤ 2548 * (X * (1e-13 * c) ^ 2) := by gcongr; exact hG68.trans hG8
  calc _ ≤ (2 * X * G ^ 2 * c + 52 * X * G ^ 4) * (49 * G ^ 2) := hFS
    _ = _ := h1
    _ ≤ (9.8e-12 + 2.548e-23) * (X * c * c) := by linarith
    _ ≤ (9.8e-12 + 2.548e-23) * 1 := by gcongr
    _ ≤ 2e-3 := by norm_num

/-- Numerical step of `ringDesignExists`: three error terms with `log N` factors are at most
`10⁻⁹`. -/
theorem ringDesignExists_muThrP_aux (N β G Gr Y : ℝ) (hN1 : 1 ≤ N) (hβ : 0 ≤ β)
    (hβ' : β ≤ 1 / 80)
    (hl1 : 1 ≤ Real.log N) (hlP : Real.log N ≤ G) (hsm : N ^ (-2 + 2 * β) * G * Real.log N ≤ 1e-13)
    (hG4 : 1e13 * G ^ 4 ≤ N ^ (β / 4)) (hGr0 : 0 ≤ Gr) (hGrG : Gr ≤ G)
    (hY : Y ≤ 0 ∨ Y ≤ 1e-5 * N ^ β) :
    Real.log N * N ^ (1 / 4 : ℝ) * (Y * (6 * (N ^ (β / 2) * Gr)) * N ^ (-2 + 11 / 4 * β)) ≤ 1e-9 ∧
    Real.log N * ((4 * Gr ^ 2 + 2) * (N ^ (-2 + 2 * β) * G)) ≤ 1e-9 ∧
    Real.log N ^ 2 * (N ^ (-4 + 4 * β) * G ^ 3) ≤ 1e-9 := by
  have hNp : 0 < N := by positivity
  obtain ⟨-, hB, hC⟩ := ringDesignExists_muThr4_aux N β G Gr Y hN1 hβ' hl1 hlP hsm
      hG4 hGr0 hGrG hY
  set L := Real.log N
  have hG1 : 1 ≤ G := hl1.trans hlP
  have hG0 : 0 ≤ G := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hrp0 : ∀ a : ℝ, 0 ≤ N ^ a := fun a ↦ Real.rpow_nonneg hNp.le a
  have hNb1 : 1 ≤ N ^ (3 / 4 * β) := Real.one_le_rpow hN1 (by linarith)
  have hW0 : 0 ≤ L ^ 6 * N ^ (3 / 4 * β) := mul_nonneg (pow_nonneg hL0 6) (hrp0 _)
  have hW : L ≤ L ^ 6 * N ^ (3 / 4 * β) :=
    (le_self_pow₀ hl1 (by norm_num)).trans (le_mul_of_one_le_right (pow_nonneg hL0 6) hNb1)
  have hW2 : L ^ 2 ≤ L ^ 6 * N ^ (3 / 4 * β) :=
    (pow_le_pow_right₀ hl1 (by norm_num)).trans (le_mul_of_one_le_right (pow_nonneg hL0 6) hNb1)
  refine ⟨?_, ?_, ?_⟩
  · have hF0 : 0 ≤ 6 * (N ^ (β / 2) * Gr) := mul_nonneg (by norm_num) (mul_nonneg (hrp0 _) hGr0)
    rcases le_or_gt Y 0 with hYle | hYpos
    · have h1 : Y * (6 * (N ^ (β / 2) * Gr)) * N ^ (-2 + 11 / 4 * β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hYle hF0) (hrp0 _)
      have h2 : L * N ^ (1 / 4 : ℝ) * (Y * (6 * (N ^ (β / 2) * Gr)) * N ^ (-2 + 11 / 4 * β)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL0 (hrp0 _)) h1
      linarith
    · have hY5 := hY.resolve_left hYpos.not_ge
      have hG2 : G ^ 2 ≤ 1e-13 * N ^ (β / 4) := by
        have h1 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ hG1 (by norm_num)
        linarith
      have hLGr : L * Gr ≤ G ^ 2 := by rw [sq]; exact mul_le_mul hlP hGrG hGr0 hG0
      have hP0 : 0 ≤ N ^ (1 / 4 : ℝ) * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β) :=
        mul_nonneg (mul_nonneg (hrp0 _) (hrp0 _)) (hrp0 _)
      have hexp : N ^ (1 / 4 : ℝ) * N ^ β * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β) * N ^
          (β / 4) ≤ 1 := by
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      have h1 : L * Gr * Y ≤ G ^ 2 * (1e-5 * N ^ β) :=
        mul_le_mul hLGr hY5 hYpos.le (pow_nonneg hG0 2)
      have h2 : G ^ 2 * (1e-5 * N ^ β) ≤ 1e-13 * N ^ (β / 4) * (1e-5 * N ^ β) :=
        mul_le_mul_of_nonneg_right hG2 (mul_nonneg (by norm_num) (hrp0 _))
      have h12 := mul_le_mul_of_nonneg_right (h1.trans h2) hP0
      calc L * N ^ (1 / 4 : ℝ) * (Y * (6 * (N ^ (β / 2) * Gr)) * N ^ (-2 + 11 / 4 * β))
          = 6 * ((L * Gr * Y) * (N ^ (1 / 4 : ℝ) * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β))) := by ring
        _ ≤ 6 * ((1e-13 * N ^ (β / 4) * (1e-5 * N ^ β)) *
            (N ^ (1 / 4 : ℝ) * N ^ (β / 2) * N ^ (-2 + 11 / 4 * β))) :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = 6e-18 * (N ^ (1 / 4 : ℝ) * N ^ β * N ^ (β / 2) * N ^
            (-2 + 11 / 4 * β) * N ^ (β / 4)) := by ring
        _ ≤ 6e-18 * 1 := mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ ≤ 1e-9 := by norm_num
  · have hQ0 : 0 ≤ N ^ (-2 + 2 * β) * G := mul_nonneg (hrp0 _) hG0
    have hc : (4 * Gr ^ 2 + 2) * (N ^ (-2 + 2 * β) * G) ≤
        (Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G) :=
      mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hGr0 4]) hQ0
    have hc0 : 0 ≤ (4 * Gr ^ 2 + 2) * (N ^ (-2 + 2 * β) * G) := mul_nonneg (by positivity) hQ0
    calc L * ((4 * Gr ^ 2 + 2) * (N ^ (-2 + 2 * β) * G))
        ≤ (L ^ 6 * N ^ (3 / 4 * β)) * ((Gr ^ 4 + 4 * Gr ^ 2 + G + 2) * (N ^ (-2 + 2 * β) * G)) :=
          mul_le_mul hW hc hc0 hW0
      _ ≤ 1e-12 := hB
      _ ≤ 1e-9 := by norm_num
  · have hR0 : 0 ≤ N ^ (-4 + 4 * β) * G ^ 3 := mul_nonneg (hrp0 _) (pow_nonneg hG0 3)
    calc L ^ 2 * (N ^ (-4 + 4 * β) * G ^ 3) ≤
          (L ^ 6 * N ^ (3 / 4 * β)) * (N ^ (-4 + 4 * β) * G ^ 3) :=
          mul_le_mul_of_nonneg_right hW2 hR0
      _ ≤ 1e-12 := hC
      _ ≤ 1e-9 := by norm_num

/-- The scale of a layer `k ≠ 0` is the scale of its parameters. -/
private theorem pl_N_of_ne_zero (T' : Tower.TowerData g κc Pr) {k : ℕ} (hk : k ≠ 0) :
    T'.pl.N k = (T'.pl.P k).N := by
  simp [Tower.TowerData.N, hk]

/-- A gauge of a layer `k ≠ 0` with a nonnegative exponent is at least `1` once `1 ≤ log N_k`. -/
private theorem one_le_gaugeL (T' : Tower.TowerData g κc Pr) {C : ℝ → ℝ} {k : ℕ} (hk : k ≠ 0)
    (hl1 : 1 ≤ Real.log (T'.pl.N k)) (h : 0 ≤ C (T'.pl.P k).β) : 1 ≤ T'.gaugeL C k := by
  rw [Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' C _ hk]; exact Real.one_le_rpow hl1 h

/-- The raw threshold bounds that `ringDesignExists` checks for every tower above `NStar`. -/
theorem ringDesignExists_raws_aux {g : RingGeom} (K : (R2 → ℝ) → R2 → R2)
    (hKg : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (b : Tower.RingBaseParams g)
    (Cr Cn Cε En NStar NncrA NdrCε NnrA NvlA thr4b : ℝ → ℝ) (Kc : Tower.ThrConsts)
    (hR0 : g.R₀ = 1) (hell0 : b.ell0 = g.R₀ / 4)
    (hCr1 : ∀ β : ℝ, 1 ≤ Cr β)
    (hCn1 : ∀ β : ℝ, 1 ≤ Cn β)
    (hEn0 : ∀ β, 0 ≤ En β)
    (hEnCn : ∀ β, En β ≤ Cn β)
    (hCn4En : ∀ β, 4 * En β + 45 ≤ Cn β)
    (hCrCn : ∀ β, Cr β ≤ Cn β)
    (hCnCε : ∀ β, Cn β ≤ Cε β)
    (hCnCε3 : ∀ β, Cn β + 3 ≤ Cε β)
    (hCn0 : ∀ β : ℝ, 0 < β → 0 < Cn β)
    (hCr0' : ∀ β : ℝ, 0 ≤ Cr β)
    (hNncrA_spec : ∀ β N : ℝ, NncrA β ≤ N →
      6 * (|Tower.NcrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1) * Real.log N ^
      (|Tower.NcrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + max (Cr β) 0) ≤ N ^ (1 / 4 : ℝ))
    (hNdrCε_spec : ∀ β : ℝ, 0 < β → ∀ N : ℝ, NdrCε β ≤ N → Tower.AbsDrift 1 1 β (Cε β) N)
    (hNnrA_spec : ∀ β : ℝ, 0 < β → ∀ N : ℝ, NnrA β ≤ N →
      6 * (|Tower.NnrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1) * Real.log N ^
      (|Tower.NnrCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + max (Cr β) 0) ≤ N ^ (β / 2))
    (hNvlA_spec : ∀ β : ℝ, 0 < β → ∀ N : ℝ, NvlA β ≤ N →
      (|Tower.NvlCRingOf g K hKg Pr β (Cr β) χ₀ hχ| + 1) * Real.log N ^
        |Tower.NvlCRingOf g K hKg Pr β
      (Cr β) χ₀ hχ| ≤ N ^ (β / 2))
    (hN_ringB : ∀ β : ℝ, Tower.NStarRing thr4b Cn Kc β ≤ NStar β)
    (hN_dom : ∀ β : ℝ, Tower.NStar (Tower.thr4Of Pr Cn 1) Cn β ≤ NStar β)
    (hN_sh : ∀ β : ℝ, NthrShRing g K hKg Pr Cr χ₀ hχ β ≤ NStar β)
    (hN_e4 : ∀ β : ℝ, Real.exp 4 ≤ NStar β)
    (hN_nondeg : ∀ β : ℝ, Tower.NthrNondeg (fun M ↦ Tower.sfRGradC M) Cr β ≤ NStar β)
    (hN_ncr : ∀ β : ℝ, Tower.NcrNthrRingOf g K hKg Pr β (Cr β) χ₀ hχ ≤ NStar β)
    (hN_ncrA : ∀ β : ℝ, NncrA β ≤ NStar β)
    (hN_drCε : ∀ β : ℝ, NdrCε β ≤ NStar β)
    (hN_nnrA : ∀ β : ℝ, NnrA β ≤ NStar β)
    (hN_nvlA : ∀ β : ℝ, NvlA β ≤ NStar β)
    (hN_e17 : ∀ β : ℝ, Real.exp 17 ≤ NStar β)
    (hthr4b2 : ∀ β : ℝ, Tower.thr4RingOf g K hKg Pr Cn χ₀ hχ β ≤ thr4b β)
    (hsmallCn : ∀ (T' : Tower.TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤
      T'.pl.N j → T'.pl.N j ^ (-2 + 2 * (T'.pl.P j).β) * T'.gaugeL Cn j * Real.log (T'.pl.N j) ≤
      1e-13 ∧ Real.log (T'.pl.N j) ≤ T'.gaugeL Cn j ∧ 1 ≤ Real.log (T'.pl.N j) ∧ 0 < T'.pl.N j ∧
      1e13 * T'.gaugeL Cn j ^ 4 ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)) : open EulerBlowup.Ring.Tower in
    (∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      4 ≤ Real.log (T'.pl.N j)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m → 1 ≤ (T'.pl.P m).M ∧
      8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
      (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
      (2 * Tower.sfRGradC (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      NthrRingOf g K hKg Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤ T'.pl.N m) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      NcrNthrRingOf g K hKg Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ ≤ T'.pl.N k) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      1 ≤ T'.pl.sigmaFlat k → (NcrCRingOf g K hKg Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NcrCRingOf g K hKg Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
          (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k * T'.pl.sigmaFlat k *
        T'.pl.N k ^ (-(1 / 2 : ℝ))) ∧ T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      NStar (T'.pl.P (k + 1)).β ≤ T'.pl.N (k + 1) → T'.pl.N k ^ 2 ≤ T'.pl.N (k + 1) →
      T'.pl.N k ^ (-((T'.pl.P k).β / 2)) ≤ T'.pl.psi0 (k + 1) * T'.pl.gaugeJ Cn k →
      (1e5 : ℝ) * Real.exp (-(1e-6 : ℝ)) ≤ b.kapC * T'.pl.Agrad k (T'.pl.manStart (k + 1)) →
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) ≤ 1e-14 * T'.pl.psi0 (k + 1) * T'.pl.varpiS k ∧
      T'.gaugeL Cn k * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k) +
      T'.gaugeL Cn (k + 1) * (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) *
        T'.gaugeL Cn (k + 1)) ≤ 1e-12 * T'.pl.psi0 (k + 1)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      NStar (T'.pl.P 1).β ≤ T'.pl.N 1 → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → T'.pl.N 1 ≤ T'.pl.N k →
      8 * (T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k +
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1) * g.r₀⁻¹ ≤ 1e-11) ∧
    (∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL Cε j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4)) ∧
    (∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N → thr4RingOf g K hKg Pr Cn χ₀ hχ β ≤ N) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      1 ≤ T'.pl.sigmaFlat k → (NnrCRingOf g K hKg Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        Real.log (T'.pl.N k) ^ NnrCRingOf g K hKg Pr (T'.pl.P k).β (Cr (T'.pl.P k).β) χ₀ hχ *
        (3.4 * T'.pl.sigmaFlat k * T'.pl.N k ^ (-1 + 4 * (T'.pl.P k).β) +
          T'.pl.N k ^ (T'.pl.P k).β * (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) *
          (T'.pl.N k ^ (-1 + 2 * (T'.pl.P k).β) + T'.pl.N k ^ (-1 + 9 / 4 * (T'.pl.P k).β))) ≤
        T'.epsJRing Cε k * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β)) * T'.pl.sigmaFlat k) ∧
      T'.gaugeL En k ≤ T'.pl.N k ^ ((T'.pl.P k).β / 4)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ) (t : ℝ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      1 ≤ T'.pl.sigmaFlat k → 0 < T'.pl.psi0 k →
      T'.pl.rho k ≤ 364.8 * T'.pl.N k ^ (T'.pl.P k).β / T'.pl.psi0 k → 10 / T'.pl.psi0 k ≤
      T'.gaugeL Cn k → 0 ≤ t - T'.pl.t k → T'.pl.sigmaFlat k * (t - T'.pl.t k) ≤
      1.2 * Real.sqrt (T'.pl.rho k) →
      (T'.epsJRing Cε k * T'.pl.sigmaFlat k + 16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^
        (-2 + 9 / 4 * (T'.pl.P k).β)) * (t - T'.pl.t k) * (T'.pl.P k).gammaStar ≤ 1 / 2) ∧
    (∀ (T' : TowerData g b.kapC Pr) (k : ℕ) (t LO LI : ℝ), 1 ≤ k → NStar (T'.pl.P k).β ≤ T'.pl.N k →
      1 ≤ T'.pl.sigmaFlat k → 0 < T'.pl.psi0 k →
      T'.pl.rho k ≤ 364.8 * T'.pl.N k ^ (T'.pl.P k).β / T'.pl.psi0 k → 10 / T'.pl.psi0 k ≤
      T'.gaugeL Cn k → 0 ≤ t - T'.pl.t k → T'.pl.sigmaFlat k * (t - T'.pl.t k) ≤
      1.2 * Real.sqrt (T'.pl.rho k) → 0 ≤ LO → LO ≤ 4 → 0 ≤ LI →
      LI ≤ 12 * (T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.pl.gaugeJ Cn k) →
      (2 * T'.pl.N k ^ (-(1 - 6 * (T'.pl.P k).β) - 5 / 4 * (T'.pl.P k).β) * T'.pl.sigmaFlat k +
        16 * T'.gaugeL Cr k ^ 3 * T'.pl.N k ^ (-2 + 9 / 4 * (T'.pl.P k).β)) * (t - T'.pl.t k) *
      (1 + LO + LI) * (T'.pl.P k).gammaStar ≤ 1 / 16) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ) (e : ℝ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      0 ≤ e → e ≤ 2 * Real.log (T'.pl.N m) + 2.4 →
      T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * e ≤ 1e-5) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ) (e : ℝ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      NStar (T'.pl.P (m + 1)).β ≤ T'.pl.N (m + 1) → T'.pl.N m ^ 2 ≤ T'.pl.N (m + 1) →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 (m + 1) * T'.pl.gaugeJ Cn m → 0 ≤ e →
      e ≤ 2.4 → (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) + T'.gaugeL Cn (m + 1) ^
        2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * e ≤ 5e-8 * T'.pl.psi0 (m + 1)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (e : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      (0.0068 : ℝ) ≤ T'.pl.psi0 1 → 0 ≤ e → e ≤ 2.4 →
      T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * e ≤ 5e-8 * T'.pl.psi0 1) ∧
    (∀ (T' : TowerData g b.kapC Pr) (m : ℕ) (e d : ℝ), 2 ≤ m → NStar (T'.pl.P (m - 1)).β ≤
      T'.pl.N (m - 1) → NStar (T'.pl.P m).β ≤ T'.pl.N m → T'.pl.N (m - 1) ^ 2 ≤ T'.pl.N m →
      1 ≤ T'.pl.sigmaFlat (m - 2) → 0 < T'.pl.psi0 (m - 1) → T'.pl.rho (m - 1) ≤
      364.8 * T'.pl.N (m - 1) ^ (T'.pl.P (m - 1)).β / T'.pl.psi0 (m - 1) → 10 / T'.pl.psi0 (m - 1) ≤
      T'.gaugeL Cn (m - 1) → T'.pl.sigmaFlat (m - 1) ≤
      T'.pl.sigmaFlat (m - 2) * Real.sqrt (T'.pl.rho (m - 1)) → 0 ≤ e →
      e * T'.pl.sigmaFlat (m - 2) ≤ 2.4 → 0 ≤ d →
      d ≤ (2.4 / T'.pl.sigmaFlat (m - 2)) * (60 / g.r₀) *
      (T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn (m - 1)) * T'.pl.N (m - 1) ^
      (-2 + 2 * T'.betaL (m - 1)) * T'.gaugeL Cn (m - 1) ^ 2 → g.r₀⁻¹ ≤ Real.log (T'.pl.N (m - 1)) →
      (e * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
        (max (T'.gaugeL Cn (m - 1)) 0 *
          (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
          T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) + d) *
      (2 +
        3 * (e * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) + T'.gaugeL Cn m ^ 2 * T'.pl.N m ^
          (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3) ∧
    (∀ (T' : TowerData g b.kapC Pr) (e d : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 → T'.pl.sigmaFlat 0 ≤
      Real.log (T'.pl.N 1) → 0 ≤ e → e ≤ 2 * Real.log (T'.pl.N 1) → 0 ≤ d →
      d ≤ 50 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ^ 2 * Real.log (T'.pl.N 1) ^ 2 →
      (e * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
        T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) + d) *
      (2 +
        3 * (e * (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
          (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
    (∀ (T' : TowerData g b.kapC Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) ∧
    (∀ (T' : TowerData g b.kapC Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) →
      8 * (1 + T'.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T'.gaugeL Cn 1 ≤ T'.gaugeL Cε 1) ∧
    (∀ (T' : TowerData g b.kapC Pr), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      3 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (Tower.excLetter En) 1)) ≤
      1 / 2 * b.ell0 ∧
      2 * (2 * (T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL (Tower.excLetter En) 1)) ≤ g.R₀ / 2) ∧
    (∀ (T' : TowerData g b.kapC Pr) (t₁ : ℝ), NStar (T'.pl.P 1).β ≤ T'.pl.N 1 →
      T'.pl.base.N0 ≤ Real.log (T'.pl.N 1) → g.r₀⁻¹ ≤ Real.log (T'.pl.N 1) → 0 ≤ t₁ →
      t₁ ≤ 2 * Real.log (T'.pl.N 1) →
      16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ T'.gaugeL Cn 1) ∧
    (∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
      (CshRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ * Real.log (T'.pl.P j).N ^
        CshRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ * (T'.pl.P j).N ^
        (-2 + 11 / 4 * (T'.pl.P j).β)) ≤ 1e-12 ∧
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
      ((T'.gaugeL Cr j ^ 4 + 4 * T'.gaugeL Cr j ^ 2 + T'.gaugeL Cn j + 2) *
        (T'.pl.N j ^ (-2 + 2 * T'.betaL j) * T'.gaugeL Cn j)) ≤ 1e-12 ∧
      Real.log (T'.pl.N j) ^ 6 * T'.pl.N j ^ (3 / 4 * (T'.pl.P j).β) *
      (T'.pl.N j ^ (-4 + 4 * T'.betaL j) * T'.gaugeL Cn j ^ 3) ≤ 1e-12) ∧
    (∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j → NStar (T'.pl.P j).β ≤ T'.pl.N j →
      NvlCRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ * Real.log (T'.pl.N j) ^
      NvlCRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ ≤
      T'.pl.N j ^ ((T'.pl.P j).β / 2)) := by
  have hslackCn : open EulerBlowup.Ring.Tower in ∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → T'.gaugeL Cn j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
    intro T' j hj hN
    obtain ⟨-, hlogP, hlog1, -, hdr⟩ := hsmallCn T' j hj hN
    linarith [le_self_pow₀ (hlog1.trans hlogP) (show 4 ≠ 0 by norm_num)]
  have hslackCε : open EulerBlowup.Ring.Tower in ∀ (T' : TowerData g b.kapC Pr) (j : ℕ), 1 ≤ j →
      NStar (T'.pl.P j).β ≤ T'.pl.N j → T'.gaugeL Cε j ≤ T'.pl.N j ^ ((T'.pl.P j).β / 4) := by
    intro T' j hj hN
    have hdr := hNdrCε_spec _ (T'.pl.P j).β_pos _ ((hN_drCε _).trans hN)
    unfold Tower.AbsDrift at hdr
    rwa [show Tower.gaugeP (Cε (T'.pl.P j).β) (T'.pl.N j) = T'.gaugeL Cε j from
      (Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cε _ (by omega)).symm, Real.rpow_one,
      one_mul] at hdr
  have hthr4 : open EulerBlowup.Ring.Tower in ∀ (β N : ℝ), 0 < β → β ≤ 1 / 80 → NStar β ≤ N →
      thr4RingOf g K hKg Pr Cn χ₀ hχ β ≤ N := fun β N hβ hβ' hN ↦
    (hthr4b2 β).trans
      (Tower.nstarRing_spec thr4b Cn Kc _ _ hβ hβ' (hCn0 _ hβ) ((hN_ringB _).trans hN)).1
  have hψ_nonneg : ∀ {N ψ G β : ℝ}, 0 < N → 1 ≤ G → N ^ (-(β / 2)) ≤ ψ * G → 0 ≤ ψ :=
    fun hN hG h ↦ (pos_of_mul_pos_left ((Real.rpow_pos_of_pos hN _).trans_le h) (by linarith)).le
  refine ⟨?_, ?_, ?_, ?_, fun T' k _ hN ↦ (hN_ncr _).trans hN, ?_, ?_, ?_, hslackCn, hslackCε,
    hthr4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T' j _ hN
    exact (Real.le_log_iff_exp_le ((Real.exp_pos 4).trans_le ((hN_e4 _).trans hN))).2
      ((hN_e4 _).trans hN)
  · intro T' m hm hN hψ
    rw [pl_N_of_ne_zero T' (by omega)] at hN hψ
    exact Tower.nthrNondeg_spec (fun M ↦ Tower.sfRGradC M) Cr (T'.pl.P m) (T'.pl.P m).β_pos
      (T'.pl.P m).β_le ((hN_nondeg _).trans hN) hψ
  · intro T' m hm hN
    have hβ := (T'.pl.P m).β_pos
    exact (Tower.nstar_spec (Tower.thr4Of Pr Cn 1) Cn _ _ hβ (hCn0 _ hβ).le
      ((hN_dom _).trans hN)).2.abs14
  · intro T' m _ hN
    exact (show Tower.NthrRingOf g K hKg Pr (T'.pl.P m).β (Cn (T'.pl.P m).β) χ₀ hχ ≤
        Tower.thr4RingOf g K hKg Pr Cn χ₀ hχ (T'.pl.P m).β by
      unfold Tower.thr4RingOf; exact le_max_left _ _).trans
      (hthr4 _ _ (T'.pl.P m).β_pos (T'.pl.P m).β_le hN)
  · intro T' k hk hN hσ
    obtain ⟨-, hlP, hl1, hNp, -⟩ := hsmallCn T' k hk hN
    have hk0 : k ≠ 0 := by omega
    refine ⟨?_, (T'.gaugeL_le_gaugeL hk0 hl1 (hEnCn _)).trans (hslackCn T' k hk hN)⟩
    rw [show (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) =
      Real.log (T'.pl.N k) ^ max (Cr (T'.pl.P k).β) 0 by rw [pl_N_of_ne_zero T' hk0]; rfl]
    exact ringDesignExists_thrNcr_aux _ _ _ _ _ _ _ ((Real.log_nonneg_iff hNp).1 (by linarith))
      hσ (one_le_gaugeL T' hk0 hl1 (by linarith [hCnCε (T'.pl.P k).β, hCn1 (T'.pl.P k).β]))
      (T'.pl.P k).β_pos (T'.pl.P k).β_le hl1 (le_max_right _ _)
      (hNncrA_spec _ _ ((hN_ncrA _).trans hN))
  · intro T' k hk hNk hNk1 hlad hψfl haman
    obtain ⟨-, hlPk, hlk1, hNkpos, hdk⟩ := hsmallCn T' k hk hNk
    obtain ⟨-, hlP1, hl11, hN1pos, hd1⟩ := hsmallCn T' (k + 1) (by omega) hNk1
    rw [show T'.pl.gaugeJ Cn k = T'.gaugeL Cn k from
      (Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn _ (by omega)).symm] at hψfl
    have hψpos := hψ_nonneg hNkpos (hlk1.trans hlPk) hψfl
    have hsq : (316 : ℝ) ≤ Real.sqrt (b.kapC * T'.pl.Agrad k (T'.pl.manStart (k + 1))) := by
      apply Real.le_sqrt_of_sq_le
      have he : (0.9999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by cega
      linarith
    have hϖ : 316 * T'.pl.psi0 (k + 1) ≤ T'.pl.varpiS k :=
      (mul_le_mul_of_nonneg_right hsq hψpos).trans_eq (mul_comm _ _)
    exact ringDesignExists_thrM_aux _ _ _ _ _ _ _ _
      ((Real.log_nonneg_iff hNkpos).1 (by linarith)) ((Real.log_nonneg_iff hN1pos).1 (by linarith))
      (hlk1.trans hlPk) (hl11.trans hlP1) (T'.pl.P k).β_pos (T'.pl.P k).β_le
      (T'.pl.P (k + 1)).β_le hdk hd1 hlad hψfl hϖ
  · intro T' k hk hNk hN1 hr0 hN1k
    obtain ⟨hsk, hlPk, hlk1, hNkpos, -⟩ := hsmallCn T' k hk hNk
    obtain ⟨hs1, hlP1, hl11, hN1pos, -⟩ := hsmallCn T' 1 le_rfl hN1
    have hlogmono : Real.log (T'.pl.N 1) ≤ Real.log (T'.pl.N k) := Real.log_le_log hN1pos hN1k
    have hGk : 0 ≤ T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k :=
      mul_nonneg (Real.rpow_nonneg hNkpos.le _) (by linarith)
    have e1 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 * g.r₀⁻¹ ≤ 1e-13 := by
      have := mul_le_mul_of_nonneg_left hr0
        (mul_nonneg (Real.rpow_nonneg hN1pos.le (-2 + 2 * T'.betaL 1)) (by linarith))
      simp only [Tower.TowerData.betaL] at this hs1 ⊢
      linarith
    have ek : T'.pl.N k ^ (-2 + 2 * (T'.pl.P k).β) * T'.gaugeL Cn k * g.r₀⁻¹ ≤ 1e-13 := by
      linarith [mul_le_mul_of_nonneg_left (hr0.trans hlogmono) hGk]
    linarith
  · intro T' k hk hN hσ
    obtain ⟨-, hlP, hl1, hNp, -⟩ := hsmallCn T' k hk hN
    have hk0 : k ≠ 0 := by omega
    refine ⟨?_, (T'.gaugeL_le_gaugeL hk0 hl1 (hEnCn _)).trans (hslackCn T' k hk hN)⟩
    rw [show (T'.pl.P k).gauge (max (Cr (T'.pl.P k).β) 0) =
        Real.log (T'.pl.N k) ^ max (Cr (T'.pl.P k).β) 0 by rw [pl_N_of_ne_zero T' hk0]; rfl,
      show T'.epsJRing Cε k = T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k by
        simp [Tower.TowerData.epsJRing, hk0]]
    exact ringDesignExists_thrNnr_aux _ _ _ _ _ _ _ ((Real.log_nonneg_iff hNp).1 (by linarith))
      hσ (one_le_gaugeL T' hk0 hl1 (by linarith [hCnCε (T'.pl.P k).β, hCn1 (T'.pl.P k).β]))
      (T'.pl.P k).β_pos hl1 (le_max_right _ _)
      (hNnrA_spec _ (T'.pl.P k).β_pos _ ((hN_nnrA _).trans hN))
  · intro T' k t hk hN hσ hψ hρ hψG hτ hστ
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' k hk hN
    have hk0 : k ≠ 0 := by omega
    rw [show (T'.pl.P k).gammaStar = 10 / T'.pl.psi0 k from rfl,
      show T'.epsJRing Cε k = T'.pl.N k ^ (-(3 * (T'.pl.P k).β / 2)) * T'.gaugeL Cε k by
        simp [Tower.TowerData.epsJRing, hk0]]
    exact (ringDesignExists_thrSt_aux _ _ _ _ _ _ _ _ _ 0 0
      ((Real.log_nonneg_iff hNp).1 (by linarith)) (T'.pl.P k).β_pos (T'.pl.P k).β_le
      (hl1.trans hlP) (one_le_gaugeL T' hk0 hl1 (zero_le_one.trans (hCr1 _)))
      (T'.gaugeL_le_gaugeL hk0 hl1 (hCrCn _))
      (hslackCε T' k hk hN) hd4 hσ hψ hρ hψG hτ hστ le_rfl (by norm_num) le_rfl
      (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hNp.le _) (by linarith)))).1
  · intro T' k t LO LI hk hN hσ hψ hρ hψG hτ hστ hLO0 hLO hLI0 hLI
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' k hk hN
    have hk0 : k ≠ 0 := by omega
    rw [show T'.pl.gaugeJ Cn k = T'.gaugeL Cn k from
      (Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn _ hk0).symm] at hLI
    rw [show (T'.pl.P k).gammaStar = 10 / T'.pl.psi0 k from rfl]
    exact (ringDesignExists_thrSt_aux _ _ _ _ (T'.gaugeL Cε k) _ _ _ _ LO LI
      ((Real.log_nonneg_iff hNp).1 (by linarith)) (T'.pl.P k).β_pos (T'.pl.P k).β_le
      (hl1.trans hlP) (one_le_gaugeL T' hk0 hl1 (zero_le_one.trans (hCr1 _)))
      (T'.gaugeL_le_gaugeL hk0 hl1 (hCrCn _))
      (hslackCε T' k hk hN) hd4 hσ hψ hρ hψG hτ hστ hLO0 hLO hLI0 hLI).2
  · intro T' m e hm hN _ he
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' m hm hN
    have hP1 : 1 ≤ T'.gaugeL Cn m := hl1.trans hlP
    have hX0 : 0 ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) := Real.rpow_nonneg hNp.le _
    have hXN : T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.pl.N m ^ ((T'.pl.P m).β / 4) ≤ 1 := by
      rw [← Real.rpow_add hNp]
      exact Real.rpow_le_one_of_one_le_of_nonpos ((Real.log_nonneg_iff hNp).1 (by linarith))
        (by linarith [(T'.pl.P m).β_le])
    have h1 := mul_le_mul_of_nonneg_left (show e ≤ 4.4 * T'.gaugeL Cn m by linarith)
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ T'.gaugeL Cn m) 2) hX0)
    have h3 : T'.gaugeL Cn m ^ 3 ≤ 1e-13 * T'.pl.N m ^ ((T'.pl.P m).β / 4) := by
      linarith [pow_le_pow_right₀ hP1 (show 3 ≤ 4 by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h3 hX0]
  · intro T' m e hm hNm hNm1 hlad hψfl he0 he
    obtain ⟨-, hlPk, hlk1, hNkpos, hdk⟩ := hsmallCn T' m hm hNm
    obtain ⟨-, hlP1, hl11, hN1pos, hd1⟩ := hsmallCn T' (m + 1) (by omega) hNm1
    rw [show T'.pl.gaugeJ Cn m = T'.gaugeL Cn m from
      (Tower.pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cn _ (by omega)).symm] at hψfl
    have h := (ringDesignExists_thrM_aux _ _ _ _ _ _ _ _
      ((Real.log_nonneg_iff hNkpos).1 (by linarith)) ((Real.log_nonneg_iff hN1pos).1 (by linarith))
      (hlk1.trans hlPk) (hl11.trans hlP1) (T'.pl.P m).β_pos (T'.pl.P m).β_le
      (T'.pl.P (m + 1)).β_le hdk hd1 hlad hψfl le_rfl).2
    have hψpos := hψ_nonneg hNkpos (hlk1.trans hlPk) hψfl
    linarith [mul_le_mul_of_nonneg_right h he0,
      mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1e-12) hψpos)]
  · intro T' e hN hψ he0 he
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' 1 le_rfl hN
    have hP1 : 1 ≤ T'.gaugeL Cn 1 := hl1.trans hlP
    have hX0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) := Real.rpow_nonneg hNp.le _
    have hXN : T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) ≤ 1 := by
      rw [← Real.rpow_add hNp]
      exact Real.rpow_le_one_of_one_le_of_nonpos ((Real.log_nonneg_iff hNp).1 (by linarith))
        (by linarith [(T'.pl.P 1).β_le])
    have h2 : T'.gaugeL Cn 1 ^ 2 ≤ 1e-13 * T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
      linarith [pow_le_pow_right₀ hP1 (show 2 ≤ 4 by norm_num)]
    linarith [mul_le_mul_of_nonneg_right h2 hX0, mul_le_mul_of_nonneg_left he
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ T'.gaugeL Cn 1) 2) hX0)]
  · intro T' m e d hm hN1' hN2' hlad hσ2 _ hρ hψG hσ12 he0 he _ hd hrL
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' (m - 1) (by omega) hN1'
    obtain ⟨-, hlP2, hl12, hNp2, hd42⟩ := hsmallCn T' m (by omega) hN2'
    have hm0 : m - 1 ≠ 0 := by omega
    rw [show T'.betaL (m - 1) = (T'.pl.P (m - 1)).β from rfl] at hd ⊢
    rw [show T'.epsJRing Cε (m - 1) = T'.pl.N (m - 1) ^ (-(3 * (T'.pl.P (m - 1)).β / 2)) *
        T'.gaugeL Cε (m - 1) by simp [Tower.TowerData.epsJRing, hm0]]
    exact ringDesignExists_thrLin_aux _ _ _ _ _ _ _ _ _ _ _ _ e d g.r₀
      ((Real.log_nonneg_iff hNp).1 (by linarith)) (T'.pl.P (m - 1)).β_pos (T'.pl.P (m - 1)).β_le
      hl1 hlP (zero_le_one.trans (one_le_gaugeL T' hm0 hl1
        (by linarith [hCnCε (T'.pl.P (m - 1)).β, hCn1 (T'.pl.P (m - 1)).β])))
      (hslackCε T' (m - 1) (by omega) hN1') hd4 hNp2 (T'.pl.P m).β_le (hl12.trans hlP2) hd42 hlad
      (by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _) hσ2 hρ hψG hσ12 he0 he hd
      hrL
  · intro T' e d hN hs0 he0 he _ hd
    obtain ⟨-, hlP, hl1, hNp, hd4⟩ := hsmallCn T' 1 le_rfl hN
    rw [show T'.betaL 1 = (T'.pl.P 1).β from rfl] at hd
    rw [show T'.epsJRing Cε 0 = T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cε 1 from rfl]
    exact ringDesignExists_thrLin1_aux _ _ _ _ _ _ e d
      ((Real.log_nonneg_iff hNp).1 (by linarith)) (T'.pl.P 1).β_pos (T'.pl.P 1).β_le hl1 hlP
      (zero_le_one.trans (one_le_gaugeL T' one_ne_zero hl1
        (by linarith [hCnCε (T'.pl.P 1).β, hCn1 (T'.pl.P 1).β])))
      (hslackCε T' 1 le_rfl hN) hd4
      (by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _) hs0 he0 he hd
  · intro T' hN
    obtain ⟨hsm, hlP, hl1, hNp, -⟩ := hsmallCn T' 1 le_rfl hN
    have h1 := le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hNp.le
      (-2 + 2 * (T'.pl.P 1).β)) (by linarith : (0 : ℝ) ≤ T'.gaugeL Cn 1)) hl1
    rw [show T'.betaL 1 = (T'.pl.P 1).β from rfl, hell0, hR0]
    exact le_min (by linarith) (by linarith)
  · intro T' hN hN0 hr0
    obtain ⟨-, hlP, hl1, hNp, -⟩ := hsmallCn T' 1 le_rfl hN
    have hL : 17 ≤ Real.log (T'.pl.N 1) := (Real.le_log_iff_exp_le hNp).2 ((hN_e17 _).trans hN)
    set L := Real.log (T'.pl.N 1)
    have hsq1 : T'.pl.base.N0 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ T'.pl.base.N0_pos.le hN0 2
    have hsq2 : g.r₀⁻¹ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (inv_pos.2 g.r₀_pos).le hr0 2
    have hcub : 8 * (1 + T'.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) ≤ L ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L),
        mul_le_mul hL hL (by norm_num) (by linarith : (0 : ℝ) ≤ L)]
    calc 8 * (1 + T'.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T'.gaugeL Cn 1 ≤ L ^ 3 * T'.gaugeL Cn 1 :=
          mul_le_mul_of_nonneg_right hcub (by linarith)
      _ = L ^ (Cn (T'.pl.P 1).β + 3) := by
          rw [show T'.gaugeL Cn 1 = L ^ (Cn (T'.pl.P 1).β) from rfl, Real.rpow_add (by linarith),
            mul_comm]
          norm_cast
      _ ≤ L ^ (Cε (T'.pl.P 1).β) := Real.rpow_le_rpow_of_exponent_le (by linarith) (hCnCε3 _)
      _ = T'.gaugeL Cε 1 := rfl
  · intro T' hN
    obtain ⟨hsm, hlP, hl1, hNp, -⟩ := hsmallCn T' 1 le_rfl hN
    have hX0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) := Real.rpow_nonneg hNp.le _
    have hXC : T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1 ≤ 1e-13 :=
      (le_mul_of_one_le_right (mul_nonneg hX0 (by linarith)) hl1).trans hsm
    have hXE := (mul_le_mul_of_nonneg_left (T'.gaugeL_le_gaugeL one_ne_zero hl1
      (C := Tower.excLetter En) (C' := Cn) (by
        change 2 * En (T'.pl.P 1).β + 40 ≤ _
        linarith [hCn4En (T'.pl.P 1).β, hEn0 (T'.pl.P 1).β])) hX0).trans hXC
    rw [show T'.betaL 1 = (T'.pl.P 1).β from rfl, hell0, hR0]
    constructor <;> linarith
  · intro T' t₁ hN hN0 hr0 ht0 ht1
    obtain ⟨-, -, -, hNp, -⟩ := hsmallCn T' 1 le_rfl hN
    have hL : 17 ≤ Real.log (T'.pl.N 1) := (Real.le_log_iff_exp_le hNp).2 ((hN_e17 _).trans hN)
    set L := Real.log (T'.pl.N 1)
    have hA : 16 * (1 + T'.pl.base.N0 + g.r₀⁻¹) * (1 + t₁) ≤ 144 * L ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right (show 1 + T'.pl.base.N0 + g.r₀⁻¹ ≤ 1 + 2 * L by linarith)
          (show 0 ≤ 1 + t₁ by linarith),
        mul_le_mul_of_nonneg_left (show 1 + t₁ ≤ 1 + 2 * L by linarith)
          (show 0 ≤ 1 + 2 * L by linarith),
        mul_le_mul_of_nonneg_right hL (show 0 ≤ L by linarith)]
    have hL4 : 144 * L ^ 2 ≤ L ^ (4 : ℕ) := by
      have hL2 : 144 ≤ L ^ 2 := by nlinarith only [hL]
      nlinarith only [hL2, sq_nonneg L]
    have hmono : L ^ ((4 : ℕ) : ℝ) ≤ L ^ (Cn (T'.pl.P 1).β) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by push_cast; linarith [hCn4En (T'.pl.P 1).β, hEn0 (T'.pl.P 1).β])
    rw [Real.rpow_natCast] at hmono
    exact hA.trans (hL4.trans hmono)
  · intro T' j hj hN
    obtain ⟨hsm, hlP, hl1, hNp, hG4⟩ := hsmallCn T' j hj hN
    have hj0 : j ≠ 0 := by omega
    rw [show T'.betaL j = (T'.pl.P j).β from rfl, ← pl_N_of_ne_zero T' hj0]
    have hsh := SolutionConstruction.nthrShRing_spec g K hKg Pr Cr χ₀ hχ (T'.pl.P j).β
      (T'.pl.P j).β_pos (T'.pl.N j) ((hN_sh _).trans hN)
    have hgP1 : 1 ≤ Tower.gaugeP (Cr (T'.pl.P j).β) (T'.pl.N j) := Real.one_le_rpow hl1 (hCr0' _)
    set Y := CshRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ *
      Real.log (T'.pl.N j) ^ CshRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ
    have hY5 : Y ≤ 0 ∨ Y ≤ 1e-5 * T'.pl.N j ^ (T'.pl.P j).β := (le_or_gt Y 0).imp_right
      fun hYpos ↦ (le_mul_of_one_le_right hYpos.le (one_le_pow₀ hgP1)).trans hsh
    exact ringDesignExists_muThr4_aux (T'.pl.N j) (T'.pl.P j).β (T'.gaugeL Cn j) (T'.gaugeL Cr j) Y
      ((Real.log_nonneg_iff hNp).1 (by linarith)) (T'.pl.P j).β_le hl1 hlP hsm hG4
      (zero_le_one.trans (one_le_gaugeL T' hj0 hl1 (hCr0' _)))
      (T'.gaugeL_le_gaugeL hj0 hl1 (hCrCn _)) hY5
  · intro T' j hj hN
    obtain ⟨-, -, hlog1, hNpos, -⟩ := hsmallCn T' j hj hN
    have hA := hNvlA_spec _ (T'.pl.P j).β_pos _ ((hN_nvlA _).trans hN)
    set c := Tower.NvlCRingOf g K hKg Pr (T'.pl.P j).β (Cr (T'.pl.P j).β) χ₀ hχ
    have hL0 : 0 ≤ Real.log (T'.pl.N j) := by linarith
    rcases le_or_gt c 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.rpow_nonneg hL0 _)).trans
        (Real.rpow_nonneg hNpos.le _)
    · rw [abs_of_pos h0] at hA
      linarith [Real.rpow_nonneg hL0 c]

end SolutionConstruction
end Ring
end EulerBlowup
