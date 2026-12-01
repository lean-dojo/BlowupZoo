/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.OrderChoice

public import AffineCore.Interface.Statement.Hypotheses
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Interface.Construction.LargenessFacets
import AffineCore.Interface.Proofs.DeliveredSizes

/-!
# Proposition 6.1, part H5: the size of the top pair

Part H5 of Proposition 6.1: on the window the top pair is at most `θ*_m = C_Θ N_m^(-7/8)` and
`|Θ_m| ≤ e^(G_hi + ε) N_m^(-7/8)`, given `(1 + Ĉ_Ω) e^(G_hi + ε) ≤ C_Θ`
(`DeliveredAmplitudeBoundStatement.proof`). Before the landing the bound comes from the windows of
Lemma S, and after it from `C_W σ_{m-1} σ_m ≤ (C_Θ - e^(G_hi + ε)) N_m^β`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

open BoussinesqBlowup Planar Cascade StageAnalysis TwoScale

namespace Interface

namespace DeliveredAmplitudeBoundStatement

/-- Under the facts of Lemma S and `(1 + Ĉ_Ω) e^(G_hi + ε) ≤ C_Θ`, the top pair is at most `θ*_m` on
the growth window and `|Θ_m| ≤ e^(G_hi + ε) N_m^(-7/8)` on the stage window. -/
private theorem h5_window (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hS : ReadoutFacts W P ε N1 k S) (hN : 0 < N P N1 m)
    (hL : (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta) :
    (∀ t ∈ S.Wwin m, ‖S.Ytop P N1 m t‖ ≤ thetaStar P N1 W.CTheta m) ∧
    (∀ t ∈ S.Iwin m,
      |S.Theta m t| ≤ Real.exp (W.Ghi + ε) * (N P N1 m) ^ (-(7 / 8 : ℝ))) := by
  have hσ : 0 < S.sigma (m - 1) := hS.sigma_pos (m - 1)
  have hWI : S.Wwin m ⊆ S.Iwin m := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 (hS.tB_lt_Tstar hm)⟩
  have hΘ : ∀ t ∈ S.Iwin m,
      S.Theta m t < 0 ∧ |S.Theta m t| ≤ Real.exp (W.Ghi + ε) * (N P N1 m) ^ (-(7 / 8 : ℝ)) :=
    fun t ht ↦ ⟨hS.theta_neg hm ht, (hS.theta_bound hm ht).1⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ (hΘ t ht).2⟩
  obtain ⟨hneg, hbd⟩ := hΘ t (hWI ht)
  have hΩ : |S.Omega m t| ≤ W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1) :=
    hS.omega_top hm ht
  have hP : S.Pamp m t = |S.Theta m t| := by
    rw [SkeletonReadout.Pamp, abs_of_neg hneg]
  have hΩhat : |S.OmegaHat P N1 m t| ≤ W.COmHat * |S.Theta m t| := by
    rw [SkeletonReadout.OmegaHat, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hN,
      div_le_iff₀ hN]
    calc S.sigma (m - 1) * |S.Omega m t|
        ≤ S.sigma (m - 1) * (W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1)) :=
          mul_le_mul_of_nonneg_left hΩ hσ.le
      _ = W.COmHat * |S.Theta m t| * N P N1 m := by grind
  have hpow : 0 ≤ (N P N1 m) ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hN.le _
  calc ‖S.Ytop P N1 m t‖ ≤ |S.Theta m t| + |S.OmegaHat P N1 m t| := norm_smul_e_add_smul_e_le _ _
    _ ≤ |S.Theta m t| + W.COmHat * |S.Theta m t| := by linarith
    _ = (1 + W.COmHat) * |S.Theta m t| := by ring
    _ ≤ (1 + W.COmHat) * (Real.exp (W.Ghi + ε) * (N P N1 m) ^ (-(7 / 8 : ℝ))) := by
        have h1 : 0 ≤ 1 + W.COmHat := by
          have := (abs_nonneg _).trans hΩhat
          nlinarith [abs_nonneg (S.Theta m t), abs_pos.mpr hneg.ne]
        exact mul_le_mul_of_nonneg_left hbd h1
    _ = ((1 + W.COmHat) * Real.exp (W.Ghi + ε)) * (N P N1 m) ^ (-(7 / 8 : ℝ)) := by ring
    _ ≤ W.CTheta * (N P N1 m) ^ (-(7 / 8 : ℝ)) := mul_le_mul_of_nonneg_right hL hpow
    _ = thetaStar P N1 W.CTheta m := by rfl

/-- After the landing time `t_B(m)`, the top pair is still at most `θ*_m`, when the drift bound
`C_W σ_{m-1} σ_m ≤ (C_Θ - e^(G_hi + ε)) N_m^β` holds. -/
private theorem h5_after (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m) (hS : ReadoutFacts W P ε N1 k S) (hN : 0 < N P N1 m)
    (hεCW : ε ≤ W.CW)
    (hstar : W.CW * S.sigma (m - 1) * S.sigma m
      ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * N P N1 m ^ beta)
    (t : ℝ) (htI : t ∈ S.Iwin m) (htb : S.tB m ≤ t) :
    ‖S.Ytop P N1 m t‖ ≤ thetaStar P N1 W.CTheta m := by
  have hσ' : 0 < S.sigma (m - 1) := hS.sigma_pos (m - 1)
  have hσ : 0 < S.sigma m := hS.sigma_pos m
  obtain ⟨hlo, hhi⟩ := hS.shear_after_birth hm (t := t) ⟨htb, htI.2⟩
  have hΩ : |S.Omega m t| ≤ W.CW * S.sigma m := by
    rw [abs_le]
    constructor
    · have : ε * S.sigma m ≤ W.CW * S.sigma m := mul_le_mul_of_nonneg_right hεCW hσ.le
      linarith
    · exact hhi
  have hΘ := (hS.theta_bound hm htI).1
  have hΩhat : |S.OmegaHat P N1 m t| ≤ W.CW * S.sigma (m - 1) * S.sigma m / N P N1 m := by
    rw [SkeletonReadout.OmegaHat, abs_div, abs_mul, abs_of_pos hσ', abs_of_pos hN,
      div_le_div_iff_of_pos_right hN]
    calc S.sigma (m - 1) * |S.Omega m t| ≤ S.sigma (m - 1) * (W.CW * S.sigma m) :=
          mul_le_mul_of_nonneg_left hΩ hσ'.le
      _ = W.CW * S.sigma (m - 1) * S.sigma m := by ring
  have hpow : (N P N1 m) ^ beta = (N P N1 m) ^ (-(7 / 8 : ℝ)) * N P N1 m := by
    rw [show beta = -(7 / 8 : ℝ) + 1 by norm_num [beta], Real.rpow_add hN, Real.rpow_one]
  have hafter : W.CW * S.sigma (m - 1) * S.sigma m / N P N1 m
      ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * (N P N1 m) ^ (-(7 / 8 : ℝ)) := by
    rw [div_le_iff₀ hN]
    calc W.CW * S.sigma (m - 1) * S.sigma m
        ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * N P N1 m ^ beta := hstar
      _ = (W.CTheta - Real.exp (W.Ghi + ε)) * (N P N1 m) ^ (-(7 / 8 : ℝ)) * N P N1 m := by grind
  calc ‖S.Ytop P N1 m t‖ ≤ |S.Theta m t| + |S.OmegaHat P N1 m t| := norm_smul_e_add_smul_e_le _ _
    _ ≤ Real.exp (W.Ghi + ε) * (N P N1 m) ^ (-(7 / 8 : ℝ))
        + (W.CTheta - Real.exp (W.Ghi + ε)) * (N P N1 m) ^ (-(7 / 8 : ℝ)) := by linarith
    _ = W.CTheta * (N P N1 m) ^ (-(7 / 8 : ℝ)) := by ring
    _ = thetaStar P N1 W.CTheta m := by simp only [thetaStar, thetaStarExp]

/-- The drift bound of `h5_after` follows from the window clauses and the largeness bound
`C_W σ_{m-1}^env σ_m^env ≤ ε N_m^β`. -/
private theorem h5_hstar (W : StageWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) (hm : 1 ≤ m) (hS : ReadoutFacts W P ε N1 k S) (hCSig : 0 ≤ W.CSig) (hCW : 0 ≤ W.CW)
    (hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hvbar : 3 / 2 < W.vbar) (hG : 1 + W.vbar < W.Ghi) (hcv : W.vbar < W.cv) (hCO : W.cv < W.COmHat)
    (hF1 : (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta)
    (hv : W.CW * (if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2))
      * (if m = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 m ^ (beta / 2)) ≤
        ε * N P N1 m ^ beta) :
    W.CW * S.sigma (m - 1) * S.sigma m ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * N P N1 m ^ beta := by
  have hm0 : m ≠ 0 := by omega
  rw [ite_eq_right hm0] at hv
  have hσ' : 0 < S.sigma (m - 1) := hS.sigma_pos (m - 1)
  have hσ : 0 < S.sigma m := hS.sigma_pos m
  have henv' : S.sigma (m - 1)
      ≤ (if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2)) := by
    by_cases h0 : m - 1 = 0
    · rw [ite_eq_left h0, h0, hS.sigma_zero]
    · rw [ite_eq_right h0]
      exact Interface.DeliveredSizesStatement.h0_sigma_le_env W P ε N1 k S hS hCSig
          (m - 1) (by omega)
          (hNpos (m - 1) (by omega)).le
  have henv : S.sigma m ≤ Real.sqrt W.CSig * N P N1 m ^ (beta / 2) :=
    Interface.DeliveredSizesStatement.h0_sigma_le_env W P ε N1 k S hS hCSig m hm (hNpos m hm).le
  have hprod : W.CW * S.sigma (m - 1) * S.sigma m
      ≤ W.CW * (if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2))
        * (Real.sqrt W.CSig * N P N1 m ^ (beta / 2)) := by
    have h1 := mul_le_mul henv' henv hσ.le (hσ'.le.trans henv')
    calc W.CW * S.sigma (m - 1) * S.sigma m = W.CW * (S.sigma (m - 1) * S.sigma m) := by ring
      _ ≤ W.CW * ((if m - 1 = 0 then P.sigma0 else Real.sqrt W.CSig * N P N1 (m - 1) ^ (beta / 2))
          * (Real.sqrt W.CSig * N P N1 m ^ (beta / 2))) := mul_le_mul_of_nonneg_left h1 hCW
      _ = _ := by ring
  have hexp : 1 ≤ Real.exp (W.Ghi + ε) := Real.one_le_exp (by linarith)
  have hroom : ε ≤ W.CTheta - Real.exp (W.Ghi + ε) := by
    have h2 : (3 / 2) * 1 ≤ W.COmHat * Real.exp (W.Ghi + ε) :=
      mul_le_mul (by linarith) hexp zero_le_one (by linarith)
    linarith
  have hNb : 0 ≤ N P N1 m ^ beta := Real.rpow_nonneg (hNpos m hm).le _
  calc W.CW * S.sigma (m - 1) * S.sigma m ≤ ε * N P N1 m ^ beta := hprod.trans hv
    _ ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * N P N1 m ^ beta := mul_le_mul_of_nonneg_right hroom hNb

/-- H5 at one stage: the window and drift bounds give `CascadeHypH5`. -/
private theorem h5_core (W : StageWindows) (Lc : CascadeLetters) (P : DesignParams)
    (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (hm : 1 ≤ m)
    (hS : ReadoutFacts W P ε N1 k S) (hN : 0 < N P N1 m)
    (hF1 : (1 + W.COmHat) * Real.exp (W.Ghi + ε) ≤ W.CTheta) (hεCW : ε ≤ W.CW)
    (hstar : W.CW * S.sigma (m - 1) * S.sigma m
      ≤ (W.CTheta - Real.exp (W.Ghi + ε)) * N P N1 m ^ beta) :
    CascadeHypH5 W Lc P B ε N1 k S m := by
  obtain ⟨hwin, hamp⟩ := h5_window W P ε N1 k S m hm hS hN hF1
  intro t ht
  refine ⟨?_, hamp t ht⟩
  by_cases htb : S.tB m ≤ t
  · exact h5_after W P ε N1 k S m hm hS hN hεCW hstar t ht htb
  · exact hwin t ⟨ht.1, le_of_lt (not_le.mp htb)⟩

end DeliveredAmplitudeBoundStatement

open Interface.DeliveredAmplitudeBoundStatement in
/-- Proposition 6.1 (H5). Every readout in standing with Theorem A, under `Largeness` and
`(1 + Ĉ_Ω) e^(G_hi + ε) ≤ C_Θ`, satisfies `CascadeHypH5` at every stage `m ≥ 1`. -/
theorem DeliveredAmplitudeBoundStatement.proof : DeliveredAmplitudeBoundStatement := by
  intro W Lc A C P B ε _ hF1 K N1 k S hA hL m hm
  have hf : ReadoutFacts W P ε N1 k S := hA.skel.facts
  have hV : W.Valid := hA.skel.valid
  have hComp : P.Compatible W := hA.skel.compatible
  have hN1 : 0 < N1 := lt_trans (Real.exp_pos 1) hL.exp_one_lt
  have hNpos : ∀ j : ℕ, 1 ≤ j → 0 < N P N1 j :=
    AffineCore.Construction.Cascade.OrderChoice.N_pos P hN1
  have hε0 : 0 ≤ ε := hA.skel.eps_pos.le
  have hε : ε ≤ 1 / 4 := hA.skel.eps_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hvbar := hV.vbar_gt
  have hCWgt := hV.CW_gt
  have hCW : 0 ≤ W.CW := by linarith
  have hεCW : ε ≤ W.CW := by linarith
  have hcv : W.vbar < W.cv := lt_of_le_of_lt (le_max_left _ _) hComp.cv_gt
  have hCO : W.cv < W.COmHat := lt_of_le_of_lt (le_max_left _ _) hComp.COmHat_gt
  have hin : S.tIn m ∈ S.Iwin m := ⟨le_rfl, lt_trans (hf.tIn_lt_tA hm)
    (lt_trans (hf.tA_lt_tOne hm) (lt_trans (hf.tOne_lt_tB hm) (hf.tB_lt_Tstar hm)))⟩
  have hCSig : 0 ≤ W.CSig := by
    have hz := hf.zeta_window hm hin
    have hHi : 0 ≤ W.zetaHi := le_trans hV.zetaLo_pos.le (hz.1.trans hz.2)
    unfold StageWindows.CSig
    exact mul_nonneg hHi (Real.exp_pos _).le
  have hv := hL.letters.afterLanding m hm
  simp only [Cascade.cascadeClockEnv] at hv
  have hstar := h5_hstar W P ε N1 k S m hm hf hCSig hCW hNpos hε0 hε hvbar hV.Ghi_gt hcv hCO hF1 hv
  exact h5_core W Lc P B ε N1 k S m hm hf (hNpos m hm) hF1 hεCW hstar

end Interface

end AffineCore
