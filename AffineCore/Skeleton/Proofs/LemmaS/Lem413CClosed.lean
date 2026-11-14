/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Skeleton.Statement.LemmaS.OldStrain
import AffineCore.Skeleton.Framework.StageAux.Lem413bCore

/-!
# Lemma 4.13 (c), the coefficients of the older layers

We prove `OldStrainCoeffsStatement` from part (a). At a time of the bootstrap window, the box
`BootBB2` of the older layers and the angle windows of part (a) bound every term of the sums that
drive the older layers: the vorticity rate `-A_j sin φ_j` (`lem_4_13_c_clause1`), the growth
coefficient `𝒢_j` (`lem_4_13_c_clause2`), the rate `rhoDotExpr` of `log |ζ_j|`
(`lem_4_13_c_clause4`, `lem_4_13_c_clause5`) and the change of the strain sums `Σ_j`
(`lem_4_13_c_clause6`, `lem_4_13_c_clause7`).

The term bounds are summed with the schedule sums of `sched_S14`, and the dominations of the letters
`kCalG`, `kRhoRate` and `kVarthetaRate` absorb the constants (`lem_4_13_c_of_dom`).
-/

public section

namespace AffineCore.LemmaS

open Set

namespace OldStrainCoeffsStatement

/-- Scalar step of the first clause: if `A / σ²` lies in `[1 - 2ε, 1 + 2ε]` and `-π ≤ φ < 0`, then
`0 ≤ -A sin φ ≤ (1 + 2ε) σ² |φ|`. -/
private theorem lem_4_13_c_omega_rate {A σ φ ε : ℝ} (hε : ε ≤ 1 / 4)
    (hlo : 1 - 2 * ε ≤ A / σ ^ 2) (hhi : A / σ ^ 2 ≤ 1 + 2 * ε) (hφ0 : φ < 0) (hφπ : -Real.pi ≤ φ) :
    0 ≤ -(A * Real.sin φ) ∧ -(A * Real.sin φ) ≤ (1 + 2 * ε) * σ ^ 2 * |φ| := by
  have hσ : 0 < σ ^ 2 := by
    rcases (sq_nonneg σ).lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, div_zero] at hlo; linarith
  have hA0 : 0 ≤ A := by
    have := (le_div_iff₀ hσ).mp hlo
    nlinarith
  have hA : A ≤ (1 + 2 * ε) * σ ^ 2 := (div_le_iff₀ hσ).mp hhi
  have hsin : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ0.le hφπ
  have habs : |Real.sin φ| ≤ |φ| := Real.abs_sin_le_abs
  rw [abs_of_nonpos hsin] at habs
  constructor
  · nlinarith
  · calc -(A * Real.sin φ) = A * (-Real.sin φ) := by ring
      _ ≤ (1 + 2 * ε) * σ ^ 2 * |φ| := mul_le_mul hA habs (by linarith) (hA0.trans hA)

/-- First clause of part (c) at one time `t`. Under the older box `BootBB2`, the polar angle bounds
`φ_j < 0` and `-φ_j ≤ 3 Cϑ s_{j+1}` of part (a) and the cone bound `2 Cϑ s_j ≤ εs s*`, the vorticity
rate `-A_j sin φ_j` of every layer `j ≤ m - 2` lies in `[0, (1 + 2ε) σ_j² |φ_j|]`. -/
private theorem lem_4_13_c_clause1 {W : LemmaSWindows} {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hε : ε ≤ 1 / 4) (hεs : εs ≤ 1 / 2)
    (hsStar0 : 0 < P.sStar) (hsStar1 : P.sStar < 1) (hB2 : BootBB2 W P ε N1 k S m t)
    (haφ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
      S.phi j t < 0 ∧ -S.phi j t ≤ 3 * W.Cvth * S.sTilt P N1 k (j + 1))
    (hS3 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 2 * W.Cvth * S.sTilt P N1 k j ≤ εs * P.sStar) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
      0 ≤ -(S.Aamp P N1 j t * Real.sin (S.phi j t)) ∧
      -(S.Aamp P N1 j t * Real.sin (S.phi j t)) ≤ (1 + 2 * ε) * S.sigma j ^ 2 * |S.phi j t| := by
  intro j hj hjm
  obtain ⟨_, _, hwin⟩ := hB2.1 j hj hjm
  obtain ⟨hφ0, hφhi⟩ := haφ j hj hjm
  have hs := hS3 (j + 1) (by omega) (by omega)
  have hsS : εs * P.sStar ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hεs hsStar0.le) (by linarith)
  have hπ : -Real.pi ≤ S.phi j t := by
    have := Real.pi_gt_three
    linarith
  exact lem_4_13_c_omega_rate hε hwin.1 hwin.2 hφ0 hπ

/-- The time ramp of every layer takes values in `[0, 1]`, because the admissible profile `η` is
monotone and runs from `0` to `1`. -/
theorem lem_4_13_c_ramp_mem {P : DesignParams} (hP : P.Admissible) (S : SkeletonReadout) (N1 : ℝ)
    (k : ℕ → ℕ) (i : ℕ) (t : ℝ) : 0 ≤ S.ramp P N1 k i t ∧ S.ramp P N1 k i t ≤ 1 := by
  unfold SkeletonReadout.ramp
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · set x := S.Gam P N1 k i * (t - S.tIn i)
    constructor
    · rcases le_or_gt x 0 with hx | hx
      · rw [hP.eta_zero x hx]
      · have h := hP.eta_mono hx.le
        rw [hP.eta_zero 0 le_rfl] at h
        exact h
    · rcases le_or_gt 1 x with hx | hx
      · rw [hP.eta_one x hx]
      · have h := hP.eta_mono hx.le
        rw [hP.eta_one 1 le_rfl] at h
        exact h

/-- The angle from layer `i` to layer `j` is the angle from layer `i` to layer `j - 1` plus the
relative tilt `ϑ_j`. -/
private theorem lem_4_13_c_thetaPair_step (S : SkeletonReadout) (i j : ℕ) (t : ℝ) :
    S.thetaPair i j t = S.thetaPair i (j - 1) t + S.vartheta j t := by
  unfold SkeletonReadout.thetaPair SkeletonReadout.vartheta
  ring

/-- The tilt windows of part (a) and the cone bound `2 Cϑ s_j ≤ εs s*` put the angle between any two
older layers `1 ≤ i < j` with `j + 1 ≤ m` in `[0, 3/4]`. On that range sine and cosine are
nonnegative and sine is increasing, which every later clause uses. -/
private theorem lem_4_13_c_theta_window {W : LemmaSWindows} {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hεs0 : 0 ≤ εs)
    (hεs : εs ≤ 1 / 2) (hcvth : 0 ≤ W.cvth) (hsStar0 : 0 < P.sStar) (hsStar1 : P.sStar < 1)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (hS3 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j ∧
      2 * W.Cvth * S.sTilt P N1 k j ≤ εs * P.sStar)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j + 1 ≤ m) :
    0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4 := by
  obtain ⟨hlo, hhi⟩ := haθ i j hi hij (by omega) (by omega)
  obtain ⟨hs0, hs⟩ := hS3 (i + 1) (by omega) (by omega)
  have hsS : εs * P.sStar ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hεs hsStar0.le) (by linarith)
  constructor
  · have : 0 ≤ 1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) := by positivity
    linarith
  · have h2 : (1 + ε) * (2 * W.Cvth * S.sTilt P N1 k (i + 1)) ≤ (1 + ε) * (εs * P.sStar) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have h3 : (1 + ε) * (εs * P.sStar) ≤ 5 / 4 * (1 / 2) :=
      mul_le_mul (by linarith) hsS (mul_nonneg hεs0 hsStar0.le) (by norm_num)
    linarith

/-- Fourth clause of part (c): the rate `rhoDotExpr` of `log |ζ_j|` is nonnegative for `j + 1 ≤ m`,
since each of its terms is a ramp times a nonnegative older vorticity times `sin θ cos θ` of an
angle in `[0, 3/4]`. -/
private theorem lem_4_13_c_clause4 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hcW : 0 ≤ W.cW)
    (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) : 0 ≤ S.rhoDotExpr P N1 k j t := by
  unfold SkeletonReadout.rhoDotExpr
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  obtain ⟨hΩlo, _, _⟩ := hB2.1 i hi.1 (by omega)
  have hΩ : 0 ≤ S.Omega i t := le_trans (by have := hσ i (by omega); positivity) hΩlo
  obtain ⟨hθ0, hθ1⟩ := hθ i j hi.1 hi.2 hjm
  have hpi := Real.pi_gt_three
  have hsin : 0 ≤ Real.sin (S.thetaPair i j t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hcos : 0 ≤ Real.cos (S.thetaPair i j t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hw := (lem_4_13_c_ramp_mem hP S N1 k i t).1
  positivity

/-- Sixth clause of part (c): the strain sum does not decrease from `Σ_{j-1}` to `Σ_j`. Each angle
to layer `j` exceeds the angle to layer `j - 1` by the nonnegative tilt `ϑ_j`, `sin²` increases on
`[0, 3/4]`, and the new term of layer `j - 1` is nonnegative. -/
private theorem lem_4_13_c_clause6 {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hcW : 0 ≤ W.cW) (hcvth : 0 ≤ W.cvth)
    (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) :
    S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t ≤ 0 := by
  unfold SkeletonReadout.SigmaK
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have : j = 1 := by omega
    subst this
    simp
  · have hsplit : Finset.Ico 1 j = Finset.Ico 1 (j - 1 + 1) := by rw [Nat.sub_add_cancel hj]
    rw [hsplit, Finset.sum_Ico_succ_top (by omega : 1 ≤ j - 1)]
    have hpi := Real.pi_gt_three
    have htop : 0 ≤ S.ramp P N1 k (j - 1) t * S.Omega (j - 1) t *
        Real.sin (S.thetaPair (j - 1) j t) ^ 2 := by
      obtain ⟨hΩlo, _, _⟩ := hB2.1 (j - 1) (by omega) (by omega)
      have hΩ : 0 ≤ S.Omega (j - 1) t :=
        le_trans (by have := hσ (j - 1) (by omega); positivity) hΩlo
      have hw := (lem_4_13_c_ramp_mem hP S N1 k (j - 1) t).1
      positivity
    have hold : ∀ i ∈ Finset.Ico 1 (j - 1),
        S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i (j - 1) t) ^ 2 ≤
          S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) ^ 2 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      obtain ⟨hΩlo, _, _⟩ := hB2.1 i hi.1 (by omega)
      have hΩ : 0 ≤ S.Omega i t := le_trans (by have := hσ i (by omega); positivity) hΩlo
      have hw := (lem_4_13_c_ramp_mem hP S N1 k i t).1
      obtain ⟨ha0, ha1⟩ := hθ i (j - 1) hi.1 hi.2 (by omega)
      obtain ⟨_, hb1⟩ := hθ i j hi.1 (by omega) hjm
      obtain ⟨hvlo, _, _⟩ := hB2.2.1 j (by omega) (by omega)
      have hv : 0 ≤ S.vartheta j t :=
        le_trans (by have := hs0 j hj2 (by omega); positivity) hvlo
      have hle : S.thetaPair i (j - 1) t ≤ S.thetaPair i j t := by
        rw [lem_4_13_c_thetaPair_step S i j t]; linarith
      have hsin : Real.sin (S.thetaPair i (j - 1) t) ≤ Real.sin (S.thetaPair i j t) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hle
      have hsa : 0 ≤ Real.sin (S.thetaPair i (j - 1) t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith)
      have hsq : Real.sin (S.thetaPair i (j - 1) t) ^ 2 ≤ Real.sin (S.thetaPair i j t) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self hsa hsin
      exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hw hΩ)
    have hsum := Finset.sum_le_sum hold
    linarith

/-- One older term of the growth coefficient: `|η_i A_i sin θ_{i,j}| ≤ (15/4) Cϑ σ_i² s_{i+1}`, from
the gradient window of `BootBB2`, the tilt window of part (a) and `ε ≤ 1/4`. It is summed in
`lem_4_13_c_clause2`. -/
private theorem lem_4_13_c_calG_term {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hCvth : 0 ≤ W.Cvth) (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j + 1 ≤ m) :
    |S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i j t)| ≤
      15 / 4 * W.Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)) := by
  obtain ⟨hw0, hw1⟩ := lem_4_13_c_ramp_mem hP S N1 k i t
  obtain ⟨_, _, hwin⟩ := hB2.1 i hi (by omega)
  have hσi : 0 < S.sigma i ^ 2 := pow_pos (hσ i (by omega)) 2
  have hlo : 1 - 2 * ε ≤ S.Aamp P N1 i t / S.sigma i ^ 2 := hwin.1
  have hhi : S.Aamp P N1 i t / S.sigma i ^ 2 ≤ 1 + 2 * ε := hwin.2
  have hA0 : 0 ≤ S.Aamp P N1 i t := by
    have h1 := (le_div_iff₀ hσi).mp hlo
    have h2 : 0 ≤ (1 - 2 * ε) * S.sigma i ^ 2 := mul_nonneg (by linarith) hσi.le
    linarith
  have hA : S.Aamp P N1 i t ≤ (1 + 2 * ε) * S.sigma i ^ 2 := (div_le_iff₀ hσi).mp hhi
  obtain ⟨hθ0, hθ1⟩ := hθ i j hi hij hjm
  have hθup := (haθ i j hi hij (by omega) (by omega)).2
  have hsin0 : 0 ≤ Real.sin (S.thetaPair i j t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by have := Real.pi_gt_three; linarith)
  have hsin : Real.sin (S.thetaPair i j t) ≤ S.thetaPair i j t := Real.sin_le hθ0
  have hs := (hs0 (i + 1) (by omega) (by omega)).le
  rw [abs_of_nonneg (by positivity)]
  calc S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i j t)
      ≤ 1 * ((1 + 2 * ε) * S.sigma i ^ 2) * (2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1)) :=
        mul_le_mul (mul_le_mul hw1 hA hA0 zero_le_one) (hsin.trans hθup) hsin0 (by positivity)
    _ = ((1 + 2 * ε) * (1 + ε)) *
        (2 * (W.Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)))) := by ring
    _ ≤ 15 / 8 * (2 * (W.Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)))) := by
        have h1 : (1 + 2 * ε) * (1 + ε) ≤ 15 / 8 := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 15 / 4 * W.Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)) := by ring

/-- Second clause of part (c): `|𝒢_j| ≤ kCalG σ_{j-1}² s_j` for `1 ≤ j ≤ m - 1`. For `j = 1` only
the base term `A₀ sin θ_{0,1}` appears, with `θ_{0,1} ≤ (1 + ε) s*`. For `j ≥ 2` the base term is at
most half of `σ_{j-1}² s_j` by the schedule bound `A₀ ≤ εs σ_{j-1}² s_j`, the older terms add up to
at most `(15/2) Cϑ σ_{j-1}² s_j` by `lem_4_13_c_calG_term` and the schedule sum, and the domination
`1/2 + 15/2 Cϑ ≤ kCalG` closes the bound. -/
private theorem lem_4_13_c_clause2 {W : LemmaSWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεs : εs ≤ 1 / 2) (hCvth : 1 ≤ W.Cvth)
    (hk_dom : 1 / 2 + 15 / 2 * W.Cvth ≤ L.kCalG)
    (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hσ0 : S.sigma 0 ^ 2 = P.A0) (hs1 : S.sTilt P N1 k 1 = P.sStar)
    (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (haθ0 : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.sStar ≤ S.thetaPair 0 j t ∧
      S.thetaPair 0 j t ≤ (1 + ε) * P.sStar)
    (hsStar0 : 0 < P.sStar) (hsStar1 : P.sStar < 1)
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    (hS14iii : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      (1 - εs) * (∑ i ∈ Finset.Icc 1 j, S.sTilt P N1 k (i + 1) * S.sigma i ^ 2) ≤
        S.sTilt P N1 k (j + 1) * S.sigma j ^ 2)
    (hS14iv : ∀ l : ℕ, 2 ≤ l → l ≤ m → P.A0 ≤ εs * (S.sigma (l - 1) ^ 2 * S.sTilt P N1 k l))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) :
    |S.calG P N1 k j t| ≤ L.kCalG * S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j := by
  have hA0pos : 0 ≤ P.A0 := by rw [← hσ0]; positivity
  have hbase : |S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 j t)| ≤
      P.A0 * |Real.sin (S.thetaPair 0 j t)| := by
    unfold SkeletonReadout.ramp SkeletonReadout.Aamp
    rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, abs_mul, abs_of_nonneg hA0pos]
  unfold SkeletonReadout.calG
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj' : j = 1 := by omega
    subst hj'
    rw [Finset.sum_range_one]
    obtain ⟨h0lo, h0hi⟩ := haθ0 1 le_rfl (by omega)
    have hθ0 : 0 ≤ S.thetaPair 0 1 t := le_trans hsStar0.le h0lo
    have hsin : |Real.sin (S.thetaPair 0 1 t)| ≤ (1 + ε) * P.sStar := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
        (by have := Real.pi_gt_three; nlinarith))]
      exact (Real.sin_le hθ0).trans h0hi
    rw [show (1 : ℕ) - 1 = 0 from rfl, hσ0, hs1]
    calc |S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 1 t)|
        ≤ P.A0 * |Real.sin (S.thetaPair 0 1 t)| := hbase
      _ ≤ P.A0 * ((1 + ε) * P.sStar) := mul_le_mul_of_nonneg_left hsin hA0pos
      _ ≤ L.kCalG * P.A0 * P.sStar := by nlinarith [mul_nonneg hA0pos hsStar0.le]
  · have hσs : 0 ≤ S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j :=
      mul_nonneg (sq_nonneg _) (hs0 j hj2 (by omega)).le
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hj,
      Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    have h0 : |S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 j t)| ≤
        1 / 2 * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) := by
      refine hbase.trans ?_
      have h1 : P.A0 * |Real.sin (S.thetaPair 0 j t)| ≤ P.A0 :=
        mul_le_of_le_one_right hA0pos (Real.abs_sin_le_one _)
      have h2 := hS14iv j hj2 (by omega)
      nlinarith
    have hterms : |∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Aamp P N1 i t *
        Real.sin (S.thetaPair i j t)| ≤
        15 / 2 * W.Cvth * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum : ∑ i ∈ Finset.Ico 1 j, |S.ramp P N1 k i t * S.Aamp P N1 i t *
          Real.sin (S.thetaPair i j t)| ≤
          ∑ i ∈ Finset.Ico 1 j, 15 / 4 * W.Cvth * (S.sigma i ^ 2 * S.sTilt P N1 k (i + 1)) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact lem_4_13_c_calG_term hP hε0 hε (by linarith) hB2 hσ hs0 haθ hθ hi.1 hi.2 hjm
      rw [← Finset.mul_sum] at hsum
      have hIco : Finset.Ico 1 j = Finset.Icc 1 (j - 1) := by rfl
      have hS := hS14iii (j - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel hj, ← hIco] at hS
      have hsw : ∑ i ∈ Finset.Ico 1 j, S.sigma i ^ 2 * S.sTilt P N1 k (i + 1) =
          ∑ i ∈ Finset.Ico 1 j, S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hsw] at hsum
      have hSsum0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 :=
        Finset.sum_nonneg fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact mul_nonneg (hs0 (i + 1) (by omega) (by omega)).le (sq_nonneg _)
      have hSsum : ∑ i ∈ Finset.Ico 1 j, S.sTilt P N1 k (i + 1) * S.sigma i ^ 2 ≤
          2 * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) := by nlinarith
      nlinarith
    calc |S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 j t) +
          ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i j t)|
        ≤ 1 / 2 * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) +
          15 / 2 * W.Cvth * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) :=
          (abs_add_le _ _).trans (add_le_add h0 hterms)
      _ = (1 / 2 + 15 / 2 * W.Cvth) * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) := by ring
      _ ≤ L.kCalG * (S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j) :=
        mul_le_mul_of_nonneg_right hk_dom hσs
      _ = L.kCalG * S.sigma (j - 1) ^ 2 * S.sTilt P N1 k j := by ring

/-- Third clause of part (c) in scalar form: if `|G| ≤ K` and `A > 0`, then
`|G Ω / A| ≤ K |Ω| / A`. -/
private theorem lem_4_13_c_clause3 {G Ω A K : ℝ} (hA : 0 < A) (hG : |G| ≤ K) :
    |G * Ω / A| ≤ K * |Ω| / A := by
  rw [abs_div, abs_mul, abs_of_pos hA]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG (abs_nonneg _)) hA.le

/-- One term of the rate of `log |ζ_j|`: `η_i Ω_i sin θ_{i,j} cos θ_{i,j} ≤ 5 CW Cϑ σ_i s_{i+1}`,
from the vorticity band of `BootBB2` and the tilt window of part (a). It is summed in
`lem_4_13_c_clause5`. -/
private theorem lem_4_13_c_rho_term {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hCvth : 0 ≤ W.Cvth) (hCW : 0 ≤ W.CW) (hcW : 0 ≤ W.cW) (hB2 : BootBB2 W P ε N1 k S m t)
    (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n) (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjm : j + 1 ≤ m) :
    S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) * Real.cos (S.thetaPair i j t) ≤
      5 * W.CW * W.Cvth * (S.sigma i * S.sTilt P N1 k (i + 1)) := by
  obtain ⟨_, hw1⟩ := lem_4_13_c_ramp_mem hP S N1 k i t
  obtain ⟨hΩlo, hΩhi, _⟩ := hB2.1 i hi (by omega)
  have hσi : 0 < S.sigma i := hσ i (by omega)
  have hΩ0 : 0 ≤ S.Omega i t := le_trans (by positivity) hΩlo
  obtain ⟨hθ0, hθ1⟩ := hθ i j hi hij hjm
  have hθup := (haθ i j hi hij (by omega) (by omega)).2
  have hpi := Real.pi_gt_three
  have hsin0 : 0 ≤ Real.sin (S.thetaPair i j t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hsin : Real.sin (S.thetaPair i j t) ≤ S.thetaPair i j t := Real.sin_le hθ0
  have hcos0 : 0 ≤ Real.cos (S.thetaPair i j t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos1 : Real.cos (S.thetaPair i j t) ≤ 1 := Real.cos_le_one _
  have hs := (hs0 (i + 1) (by omega) (by omega)).le
  calc S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) * Real.cos (S.thetaPair i j t)
      ≤ 1 * (2 * W.CW * S.sigma i) * (2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1)) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul hw1 hΩhi hΩ0 zero_le_one) (hsin.trans hθup) hsin0
          (by positivity)) hcos1 hcos0 (by positivity)
    _ = (4 * (1 + ε)) * (W.CW * W.Cvth * (S.sigma i * S.sTilt P N1 k (i + 1))) := by ring
    _ ≤ 5 * (W.CW * W.Cvth * (S.sigma i * S.sTilt P N1 k (i + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 5 * W.CW * W.Cvth * (S.sigma i * S.sTilt P N1 k (i + 1)) := by ring

/-- Fifth clause of part (c): the rate `rhoDotExpr` of `log |ζ_j|` is at most
`kRhoRate s_j σ_{j-1}`. The terms of `lem_4_13_c_rho_term` add up, through the schedule sum
`(1 - εs) Σ σ_i s_{i+1} ≤ s_j σ_{j-1}`, to at most `10 CW Cϑ s_j σ_{j-1}`, and
`10 CW Cϑ ≤ kRhoRate`. -/
private theorem lem_4_13_c_clause5 {W : LemmaSWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεs : εs ≤ 1 / 2) (hCvth : 0 ≤ W.Cvth) (hCW : 0 ≤ W.CW)
    (hcW : 0 ≤ W.cW) (hk_dom : 10 * W.CW * W.Cvth ≤ L.kRhoRate)
    (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hs1 : 0 < S.sTilt P N1 k 1) (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    (hS14i : ∀ l : ℕ, 3 ≤ l → l ≤ m →
      (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), S.sigma i * S.sTilt P N1 k (i + 1)) ≤
        S.sTilt P N1 k (l - 1) * S.sigma (l - 2))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) :
    S.rhoDotExpr P N1 k j t ≤ L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) := by
  have hK : 0 ≤ L.kRhoRate := le_trans (by positivity) hk_dom
  unfold SkeletonReadout.rhoDotExpr
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj' : j = 1 := by omega
    subst hj'
    rw [Finset.Ico_self, Finset.sum_empty]
    have := hσ 0 (by omega)
    positivity
  · have hsum : ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t *
        Real.sin (S.thetaPair i j t) * Real.cos (S.thetaPair i j t) ≤
        ∑ i ∈ Finset.Ico 1 j, 5 * W.CW * W.Cvth * (S.sigma i * S.sTilt P N1 k (i + 1)) :=
      Finset.sum_le_sum fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact lem_4_13_c_rho_term hP hε0 hε hCvth hCW hcW hB2 hσ hs0 haθ hθ hi.1 hi.2 hjm
    rw [← Finset.mul_sum] at hsum
    have hIco : Finset.Ico 1 j = Finset.Icc 1 (j + 1 - 2) := by rfl
    have hS := hS14i (j + 1) (by omega) hjm
    rw [← hIco, show j + 1 - 1 = j from rfl, show j + 1 - 2 = j - 1 from rfl] at hS
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) :=
      Finset.sum_nonneg fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        exact mul_nonneg (hσ i (by omega)).le (hs0 (i + 1) (by omega) (by omega)).le
    have hsσ : 0 ≤ S.sTilt P N1 k j * S.sigma (j - 1) :=
      mul_nonneg (hs0 j hj2 (by omega)).le (hσ (j - 1) (by omega)).le
    have hbound : ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) ≤
        2 * (S.sTilt P N1 k j * S.sigma (j - 1)) := by nlinarith
    have hC : 0 ≤ 5 * W.CW * W.Cvth := by positivity
    calc ∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t *
          Real.sin (S.thetaPair i j t) * Real.cos (S.thetaPair i j t)
        ≤ 5 * W.CW * W.Cvth * ∑ i ∈ Finset.Ico 1 j, S.sigma i * S.sTilt P N1 k (i + 1) := hsum
      _ ≤ 5 * W.CW * W.Cvth * (2 * (S.sTilt P N1 k j * S.sigma (j - 1))) :=
          mul_le_mul_of_nonneg_left hbound hC
      _ = 10 * W.CW * W.Cvth * (S.sTilt P N1 k j * S.sigma (j - 1)) := by ring
      _ ≤ L.kRhoRate * (S.sTilt P N1 k j * S.sigma (j - 1)) := mul_le_mul_of_nonneg_right hk_dom hsσ
      _ = L.kRhoRate * S.sTilt P N1 k j * S.sigma (j - 1) := by ring

/-- For `0 ≤ b ≤ a ≤ 3/4`, `sin² a - sin² b ≤ (a - b)(a + b)`. It bounds the change of a strain term
when the angle grows by `ϑ_j` in `lem_4_13_c_clause7`. -/
private theorem lem_4_13_c_sin_sq_sub {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 3 / 4) :
    Real.sin a ^ 2 - Real.sin b ^ 2 ≤ (a - b) * (a + b) := by
  have hpi := Real.pi_gt_three
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi (hb.trans hab) (by linarith)
  have hsb : 0 ≤ Real.sin b := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  have h1 : Real.sin a - Real.sin b ≤ a - b := by
    have h := Real.abs_sin_sub_sin_le a b
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at h
    exact le_trans (le_abs_self _) h
  have h2 : Real.sin a + Real.sin b ≤ a + b :=
    add_le_add (Real.sin_le (hb.trans hab)) (Real.sin_le hb)
  have h3 : 0 ≤ Real.sin a + Real.sin b := add_nonneg hsa hsb
  calc Real.sin a ^ 2 - Real.sin b ^ 2 =
        (Real.sin a - Real.sin b) * (Real.sin a + Real.sin b) := by ring
    _ ≤ (a - b) * (a + b) := mul_le_mul h1 h2 h3 (by linarith)

/-- Seventh clause of part (c): given that `Σ_{j-1} - Σ_j ≤ 0`, its size is at most
`ϑ_j kVarthetaRate (σ_{j-1} s_j + 𝔰_j)`, with `𝔰_j` the rate scale `frakS`. The new term of layer
`j - 1` contributes at most `4 CW Cϑ ϑ_j σ_{j-1} s_j`, each older term changes by at most
`10 CW Cϑ ϑ_j σ_i s_{i+1}` through `lem_4_13_c_sin_sq_sub`, the older sum is at most `2 𝔰_j` by the
schedule sum, and `20 CW Cϑ ≤ kVarthetaRate` closes the bound. -/
private theorem lem_4_13_c_clause7 {W : LemmaSWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {t : ℝ} (hP : P.Admissible) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 4) (hεs : εs ≤ 1 / 2) (hCvth : 0 ≤ W.Cvth) (hCW : 0 ≤ W.CW)
    (hcW : 0 ≤ W.cW) (hcvth : 0 ≤ W.cvth) (hsStar0 : 0 < P.sStar) (hsStar1 : P.sStar < 1)
    (hk_dom : 20 * W.CW * W.Cvth ≤ L.kVarthetaRate)
    (hB2 : BootBB2 W P ε N1 k S m t) (hσ : ∀ n : ℕ, n < m → 0 < S.sigma n)
    (hs1 : 0 < S.sTilt P N1 k 1) (hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j)
    (hS3 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j ∧
      2 * W.Cvth * S.sTilt P N1 k j ≤ εs * P.sStar)
    (haθ : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ m → ¬(i = m - 1 ∧ j = m) →
      1 / 2 * W.cvth * S.sTilt P N1 k (i + 1) ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 2 * W.Cvth * (1 + ε) * S.sTilt P N1 k (i + 1))
    (hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧ S.thetaPair i j t ≤ 3 / 4)
    (hS14i : ∀ l : ℕ, 3 ≤ l → l ≤ m →
      (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), S.sigma i * S.sTilt P N1 k (i + 1)) ≤
        S.sTilt P N1 k (l - 1) * S.sigma (l - 2))
    {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m)
    (h6 : S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t ≤ 0) :
    |S.SigmaK P N1 k (j - 1) t - S.SigmaK P N1 k j t| ≤
      S.vartheta j t * (L.kVarthetaRate *
        (S.sigma (j - 1) * S.sTilt P N1 k j + frakS P N1 k S j)) := by
  have hK : 0 ≤ L.kVarthetaRate := le_trans (by positivity) hk_dom
  obtain ⟨hvlo, hvhi, _⟩ := hB2.2.1 j hj (by omega)
  have hsj : 0 < S.sTilt P N1 k j := by grind
  have hv0 : 0 ≤ S.vartheta j t := le_trans (by positivity) hvlo
  have hfrak0 : 0 ≤ frakS P N1 k S j := by
    unfold frakS; split_ifs
    · exact le_rfl
    · exact mul_nonneg (hs0 (j - 1) (by omega) (by omega)).le (hσ (j - 2) (by omega)).le
  rw [abs_of_nonpos h6, neg_sub]
  unfold SkeletonReadout.SigmaK
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj' : j = 1 := by omega
    subst hj'
    simp only [Nat.sub_self, Finset.Ico_self, Finset.sum_empty, sub_zero,
      show Finset.Ico 1 0 = ∅ from rfl]
    have := hσ 0 (by omega)
    positivity
  · have hv1 : S.vartheta j t ≤ 3 / 4 := by
      have hs := (hS3 j hj2 (by omega)).2
      have hsS : εs * P.sStar ≤ 1 / 2 :=
        le_trans (mul_le_mul_of_nonneg_right hεs hsStar0.le) (by linarith)
      linarith
    have hpi := Real.pi_gt_three
    have hsplit : Finset.Ico 1 j = Finset.Ico 1 (j - 1 + 1) := by rw [Nat.sub_add_cancel hj]
    rw [hsplit, Finset.sum_Ico_succ_top (by omega : 1 ≤ j - 1)]
    have htop : S.ramp P N1 k (j - 1) t * S.Omega (j - 1) t *
        Real.sin (S.thetaPair (j - 1) j t) ^ 2 ≤
        S.vartheta j t * (4 * W.CW * W.Cvth * (S.sigma (j - 1) * S.sTilt P N1 k j)) := by
      have hθv : S.thetaPair (j - 1) j t = S.vartheta j t := rfl
      rw [hθv]
      obtain ⟨_, hw1⟩ := lem_4_13_c_ramp_mem hP S N1 k (j - 1) t
      obtain ⟨hΩlo, hΩhi, _⟩ := hB2.1 (j - 1) (by omega) (by omega)
      have hσj : 0 < S.sigma (j - 1) := hσ (j - 1) (by omega)
      have hΩ0 : 0 ≤ S.Omega (j - 1) t := le_trans (by positivity) hΩlo
      have hsin0 : 0 ≤ Real.sin (S.vartheta j t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith)
      have hsin : Real.sin (S.vartheta j t) ≤ S.vartheta j t := Real.sin_le hv0
      have hsq : Real.sin (S.vartheta j t) ^ 2 ≤
          S.vartheta j t * (2 * W.Cvth * S.sTilt P N1 k j) := by
        rw [pow_two]
        exact mul_le_mul hsin (hsin.trans hvhi) hsin0 hv0
      calc S.ramp P N1 k (j - 1) t * S.Omega (j - 1) t * Real.sin (S.vartheta j t) ^ 2
          ≤ 1 * (2 * W.CW * S.sigma (j - 1)) * (S.vartheta j t * (2 * W.Cvth * S.sTilt P N1 k j)) :=
            mul_le_mul (mul_le_mul hw1 hΩhi hΩ0 zero_le_one) hsq (sq_nonneg _) (by positivity)
        _ = S.vartheta j t * (4 * W.CW * W.Cvth * (S.sigma (j - 1) * S.sTilt P N1 k j)) := by ring
    have hold : ∀ i ∈ Finset.Ico 1 (j - 1),
        S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i j t) ^ 2 -
          S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i (j - 1) t) ^ 2 ≤
        S.vartheta j t * (10 * W.CW * W.Cvth) * (S.sigma i * S.sTilt P N1 k (i + 1)) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      obtain ⟨_, hw1⟩ := lem_4_13_c_ramp_mem hP S N1 k i t
      obtain ⟨hΩlo, hΩhi, _⟩ := hB2.1 i hi.1 (by omega)
      have hσi : 0 < S.sigma i := hσ i (by omega)
      have hΩ0 : 0 ≤ S.Omega i t := le_trans (by positivity) hΩlo
      obtain ⟨hb0, hb1⟩ := hθ i (j - 1) hi.1 hi.2 (by omega)
      obtain ⟨_, ha1⟩ := hθ i j hi.1 (by omega) hjm
      have haup := (haθ i j hi.1 (by omega) (by omega) (by omega)).2
      have hbup := (haθ i (j - 1) hi.1 hi.2 (by omega) (by omega)).2
      have hstep : S.thetaPair i j t = S.thetaPair i (j - 1) t + S.vartheta j t :=
        lem_4_13_c_thetaPair_step S i j t
      have hba : S.thetaPair i (j - 1) t ≤ S.thetaPair i j t := by rw [hstep]; linarith
      have hdiff := lem_4_13_c_sin_sq_sub hb0 hba ha1
      have hsum2 : S.thetaPair i j t + S.thetaPair i (j - 1) t ≤
          5 * W.Cvth * S.sTilt P N1 k (i + 1) := by
        nlinarith
      have hprod : (S.thetaPair i j t - S.thetaPair i (j - 1) t) *
          (S.thetaPair i j t + S.thetaPair i (j - 1) t)
          ≤ S.vartheta j t * (5 * W.Cvth * S.sTilt P N1 k (i + 1)) := by
        rw [show S.thetaPair i j t - S.thetaPair i (j - 1) t = S.vartheta j t by rw [hstep]; ring]
        exact mul_le_mul_of_nonneg_left hsum2 hv0
      rw [← mul_sub]
      calc S.ramp P N1 k i t * S.Omega i t *
            (Real.sin (S.thetaPair i j t) ^ 2 - Real.sin (S.thetaPair i (j - 1) t) ^ 2)
          ≤ 1 * (2 * W.CW * S.sigma i) * (S.vartheta j t * (5 * W.Cvth * S.sTilt P N1 k (i + 1))) :=
            mul_le_mul (mul_le_mul hw1 hΩhi hΩ0 zero_le_one) (hdiff.trans hprod)
              (by nlinarith [Real.sin_le_sin_of_le_of_le_pi_div_two
                   (by linarith : -(Real.pi / 2) ≤ S.thetaPair i (j - 1) t) (by linarith) hba,
                Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith)]) (by positivity)
        _ = S.vartheta j t * (10 * W.CW * W.Cvth) * (S.sigma i * S.sTilt P N1 k (i + 1)) := by ring
    have holdsum := Finset.sum_le_sum hold
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at holdsum
    have hsched : ∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i * S.sTilt P N1 k (i + 1) ≤
        2 * frakS P N1 k S j := by
      rcases Nat.lt_or_ge j 3 with hj3 | hj3
      · have : j = 2 := by omega
        subst this
        simp [frakS]
      · have hIco : Finset.Ico 1 (j - 1) = Finset.Icc 1 (j - 2) := by rfl
        have hS := hS14i j hj3 (by omega)
        rw [← hIco] at hS
        have hfr : frakS P N1 k S j = S.sTilt P N1 k (j - 1) * S.sigma (j - 2) := by
          unfold frakS; rw [ite_eq_right (by omega)]
        rw [hfr]
        have hsum0 : 0 ≤ ∑ i ∈ Finset.Ico 1 (j - 1), S.sigma i * S.sTilt P N1 k (i + 1) :=
          Finset.sum_nonneg fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            exact mul_nonneg (hσ i (by omega)).le (hs0 (i + 1) (by omega) (by omega)).le
        nlinarith
    have hC : 0 ≤ S.vartheta j t * (10 * W.CW * W.Cvth) := by positivity
    have hσs : 0 ≤ S.sigma (j - 1) * S.sTilt P N1 k j :=
      mul_nonneg (hσ (j - 1) (by omega)).le hsj.le
    have hKv : 20 * W.CW * W.Cvth * (S.sigma (j - 1) * S.sTilt P N1 k j + frakS P N1 k S j) ≤
        L.kVarthetaRate * (S.sigma (j - 1) * S.sTilt P N1 k j + frakS P N1 k S j) :=
      mul_le_mul_of_nonneg_right hk_dom (add_nonneg hσs hfrak0)
    nlinarith [mul_le_mul_of_nonneg_left hsched hC, mul_le_mul_of_nonneg_left hKv hv0]

/-- A gradient whose ratio `A / σ²` lies in `[1 - 2ε, 1 + 2ε]` with `ε ≤ 1/4` and `σ > 0` is
positive. It supplies `A_j > 0` for the third clause. -/
private theorem lem_4_13_c_A_pos {A σ ε : ℝ} (hε : ε ≤ 1 / 4) (hσ : 0 < σ)
    (hwin : (Window.relTol (2 * ε)).Mem (A / σ ^ 2)) : 0 < A := by
  have hlo : 1 - 2 * ε ≤ A / σ ^ 2 := hwin.1
  have h1 := (le_div_iff₀ (pow_pos hσ 2)).mp hlo
  have h2 : 0 < (1 - 2 * ε) * σ ^ 2 := mul_pos (by linarith) (pow_pos hσ 2)
  linarith

/-- Part (c) of Lemma 4.13 on every family readout, from part (a) and the three dominations
`1/2 + 15/2 Cϑ ≤ kCalG`, `10 CW Cϑ ≤ kRhoRate` and `20 CW Cϑ ≤ kVarthetaRate` taken as hypotheses.
At each time it collects the box, the angle windows and the schedule sums and assembles the seven
clauses. -/
private theorem lem_4_13_c_of_dom (ha : OldStrainAnglesStatement) :
    ForallStanding fun W L P ε εs N1 k ↦
    KAdmissible P k →
    ScheduleFacts W P εs N1 k (Protocol.readout W P N1 k).sigma →
    1 / 2 + 15 / 2 * W.Cvth ≤ L.kCalG → 10 * W.CW * W.Cvth ≤ L.kRhoRate →
    20 * W.CW * W.Cvth ≤ L.kVarthetaRate →
    ∀ m : ℕ,
    NoDefaultRuns (Protocol.protocolData W.CS P N1 k).pr (Protocol.protocolData W.CS P N1 k).th
      (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) (m - 1)) →
    ∀ lam : ℝ, lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k m) → ∀ t' : ℝ,
      OldStrainCoeffs W L P ε εs N1 k (Protocol.familyReadout W P N1 k m lam) m t' := by
  intro W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF hdomG hdomR hdomV m hND lam hlam t'
    h2m hJ hH hB t ht
  set S := Protocol.familyReadout W P N1 k m lam
  have hε4 : ε ≤ 1 / 4 := le_trans hε' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεs2 : εs ≤ 1 / 2 := hSm.epss_le_half
  have hcvth : 0 ≤ W.cvth := hW.cvth_pos.le
  have hCvth : 1 ≤ W.Cvth := hW.Cvth_gt.le
  have hcW : 0 ≤ W.cW := hW.cW_pos.le
  have hCW : 0 ≤ W.CW := by have := hW.CW_gt; have := hW.vbar_gt; linarith
  have hsStar0 := hP.sStar_pos
  have hsStar1 := hP.sStar_lt_one
  have hσ : ∀ n : ℕ, n < m → 0 < S.sigma n := hH.1.sigma_pos
  have hσ0 : S.sigma 0 ^ 2 = P.A0 := by
    rw [hH.1.sigma_zero]; exact Real.sq_sqrt (by linarith [hP.one_le_A0])
  have hs1 : S.sTilt P N1 k 1 = P.sStar := by rfl
  have hsig : S.sigma = (Protocol.readout W P N1 k).sigma := rfl
  have hSF' : ScheduleFacts W P εs N1 k S.sigma := by rw [hsig]; exact hSF
  have hSFm := hSF' m (Skeleton.StageAux.OldStrainErrorsCore.clockLaw _ _ _ _ _ _ _ _ _ hH)
  have hS3 : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      0 < S.sTilt P N1 k j ∧ 2 * W.Cvth * S.sTilt P N1 k j ≤ εs * P.sStar := fun j hj hjm ↦
    ⟨(hSFm.2.2.1.1 j hj hjm).1, (hSFm.2.2.1.1 j hj hjm).2.2.2.2.2.1⟩
  have hs0 : ∀ j : ℕ, 2 ≤ j → j ≤ m → 0 < S.sTilt P N1 k j := fun j hj hjm ↦ (hS3 j hj hjm).1
  have hS14 := hSFm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS14i : ∀ l : ℕ, 3 ≤ l → l ≤ m →
      (1 - εs) * (∑ i ∈ Finset.Icc 1 (l - 2), S.sigma i * S.sTilt P N1 k (i + 1)) ≤
        S.sTilt P N1 k (l - 1) * S.sigma (l - 2) := fun l hl hlm ↦ (hS14.1 l hl hlm).2.2.2.2.1
  have hS14iii : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
      (1 - εs) * (∑ i ∈ Finset.Icc 1 j, S.sTilt P N1 k (i + 1) * S.sigma i ^ 2) ≤
        S.sTilt P N1 k (j + 1) * S.sigma j ^ 2 := hS14.2.2.1
  have hS14iv : ∀ l : ℕ, 2 ≤ l → l ≤ m → P.A0 ≤ εs * (S.sigma (l - 1) ^ 2 * S.sTilt P N1 k l) :=
    hS14.2.2.2.1
  have hB2 : BootBB2 W P ε N1 k S m t := hB.2 t ht
  have hA := ha W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hND lam hlam t'
      h2m hJ hH hB t ht
  have haθ := hA.2.1
  have haθ0 := hA.2.2.1
  have haφ : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 →
      S.phi j t < 0 ∧ -S.phi j t ≤ 3 * W.Cvth * S.sTilt P N1 k (j + 1) := fun j hj hjm ↦
    ⟨(hA.2.2.2.1 j hj hjm).2.1, (hA.2.2.2.1 j hj hjm).2.2.2⟩
  have hθ : ∀ i j : ℕ, 1 ≤ i → i < j → j + 1 ≤ m → 0 ≤ S.thetaPair i j t ∧
      S.thetaPair i j t ≤ 3 / 4 :=
    fun i j hi hij hjm ↦
      lem_4_13_c_theta_window hε.le hε4 hεs.le hεs2 hcvth hsStar0 hsStar1 haθ hS3 hi hij hjm
  refine ⟨lem_4_13_c_clause1 hε4 hεs2 hsStar0 hsStar1 hB2 haφ (fun j hj hjm ↦ (hS3 j hj hjm).2), ?_⟩
  intro j hj hjm
  have hjm' : j + 1 ≤ m := by omega
  have h2 := lem_4_13_c_clause2 hP hε.le hε4 hεs2 hCvth hdomG hB2 hσ hσ0 hs1 hs0 haθ haθ0
    hsStar0 hsStar1 hθ hS14iii hS14iv hj hjm'
  have hApos : 0 < S.Aamp P N1 j t := by
    rcases Nat.lt_or_ge j (m - 1) with hlt | hge
    · exact lem_4_13_c_A_pos hε4 (hσ j (by omega)) (hB2.1 j hj (by omega)).2.2
    · have hjeq : j = m - 1 := by omega
      rw [hjeq]
      exact lem_4_13_c_A_pos hε4 (hσ (m - 1) (by omega)) hB2.2.2
  have h6 := lem_4_13_c_clause6 hP hcW hcvth hB2 hσ hs0 hθ hj hjm'
  have hs1pos : 0 < S.sTilt P N1 k 1 := by rw [hs1]; exact hsStar0
  refine ⟨h2, lem_4_13_c_clause3 hApos h2, lem_4_13_c_clause4 hP hcW hB2 hσ hθ hj hjm',
    lem_4_13_c_clause5 hP hε.le hε4 hεs2 (by linarith) hCW hcW hdomR hB2 hσ hs1pos hs0 haθ hθ
      hS14i hj hjm', h6,
    lem_4_13_c_clause7 hP hε.le hε4 hεs2 (by linarith) hCW hcW hcvth hsStar0 hsStar1 hdomV hB2
      hσ hs1pos hs0 hS3 haθ hθ hS14i hj hjm' h6⟩

end OldStrainCoeffsStatement

open LemmaS.OldStrainCoeffsStatement in
/-- Given part (a) of Lemma 4.13 on the kick family, part (c) holds there as well: the vorticity
rates, the growth coefficients, the rates of `log |ζ_j|` and the changes of the strain sums of the
older layers obey the bounds of `OldStrainCoeffs`. The three dominations come from `L.Dominates`. -/
theorem OldStrainCoeffsStatement.proof (ha : OldStrainAnglesStatement) : OldStrainCoeffsStatement :=
  fun W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF m hND lam hlam t' ↦
    lem_4_13_c_of_dom ha W L P ε εs N1 k hW hL hD hP hC hε hε' hεs hSm hk hSF hD.kCalG_dom
      hD.kRhoRate_dom hD.kVarthetaRate_dom m hND lam hlam t'

end AffineCore.LemmaS
