/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.Closure
import AffineCore.Skeleton.Framework.StageAux.ClockOldAmps

/-!
# Landing amplitude and old amplitudes for the clock step

Helpers of `ClockStepClosed.proof`, which proves the clock step of Lemma S: the
facts about stage `m` at its landing time `t_b` that fix the next gradient scale `σ_m`
(`StageAnalysis.ClockStep`). Here `cs_ampLand` turns the landing windows for `log ‖ζ_m‖` and for the
amplitude `-Θ_m` into the window
`(1 - K εs) e^(1 + I_0) N_m^β ≤ A_m ≤ (3/2 + K εs) e^(1 + v̄ + K εs) N_m^β` for the gradient
amplitude, `cs_oldSum` shows that the older layers carry at most `K εs A_m` of gradient, and
`cs_tilt_tail_le` sums the tilts of the later stages.
-/

public section

noncomputable section
open Set

namespace AffineCore.Construction.StageAnalysis.ClockStepAux

open AffineCore.StageAnalysis

/-- Arithmetic core of `cs_ampLand`: if `χ` lies within `e^(± a ε)` of `[1, 3/2]` and `P` within
`e^(c - b ε)` and `e^(d + b ε)` of `Q`, then `N χ P` lies between `(1 - K ε) e^c N Q` and
`(3/2 + K ε) e^(d + K ε) N Q` for `a + b ≤ K`. -/
private theorem cs_amp_core {N χ Pm Q a b c d ε K : ℝ} (hN : 0 < N) (hQ : 0 < Q) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : a + b ≤ K)
    (hχ : Real.exp (-(a * ε)) ≤ χ ∧ χ ≤ 3 / 2 * Real.exp (a * ε))
    (hP : Real.exp (c - b * ε) * Q ≤ Pm ∧ Pm ≤ Real.exp (d + b * ε) * Q) :
    (1 - K * ε) * Real.exp c * (N * Q) ≤ N * χ * Pm ∧
      N * χ * Pm ≤ (3 / 2 + K * ε) * Real.exp (d + K * ε) * (N * Q) := by
  have hχ0 : 0 ≤ χ := (Real.exp_pos _).le.trans hχ.1
  have hP0 : 0 ≤ Pm := le_trans (mul_pos (Real.exp_pos _) hQ).le hP.1
  constructor
  · have h1 : N * (Real.exp (-(a * ε)) * (Real.exp (c - b * ε) * Q)) ≤ N * χ * Pm := by
      rw [mul_assoc N χ Pm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hχ.1 hP.1 (mul_pos (Real.exp_pos _) hQ).le hχ0)
        hN.le
    have h2 : Real.exp (-(a * ε)) * Real.exp (c - b * ε) =
        Real.exp c * Real.exp (-((a + b) * ε)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 : 1 - K * ε ≤ Real.exp (-((a + b) * ε)) := by
      have := Real.add_one_le_exp (-((a + b) * ε))
      nlinarith [mul_le_mul_of_nonneg_right hK hε]
    calc (1 - K * ε) * Real.exp c * (N * Q) ≤ Real.exp (-((a + b) * ε)) * Real.exp c * (N * Q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
            (mul_pos hN hQ).le
      _ = N * (Real.exp (-(a * ε)) * (Real.exp (c - b * ε) * Q)) := by grind
      _ ≤ N * χ * Pm := h1
  · have h1 : N * χ * Pm ≤ N * (3 / 2 * Real.exp (a * ε) * (Real.exp (d + b * ε) * Q)) := by
      rw [mul_assoc N χ Pm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hχ.2 hP.2 hP0 (by positivity)) hN.le
    have h2 : Real.exp (a * ε) * Real.exp (d + b * ε) = Real.exp (d + (a + b) * ε) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (d + (a + b) * ε) ≤ Real.exp (d + K * ε) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hK hε])
    have hKε : 0 ≤ K * ε := mul_nonneg (le_trans (by linarith) hK) hε
    calc N * χ * Pm ≤ N * (3 / 2 * Real.exp (a * ε) * (Real.exp (d + b * ε) * Q)) := h1
      _ = 3 / 2 * (Real.exp (a * ε) * Real.exp (d + b * ε)) * (N * Q) := by ring
      _ ≤ (3 / 2 + K * ε) * Real.exp (d + K * ε) * (N * Q) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) h3 (Real.exp_pos _).le (by linarith)) (mul_pos hN hQ).le

/-- Landing window of the gradient amplitude: from `log ‖ζ_m‖ ∈ [-k_ρ εs, log (3/2) + k_ρ εs]` and
`-Θ_m ∈ [e^(1 + I_0 - k_G εs), e^(1 + v̄ + k_G εs)] N_m^(-7/8)` at `t_b`, the amplitude
`A_m = N_m ‖ζ_m‖ (-Θ_m)` lies in
`[(1 - K εs) e^(1 + I_0), (3/2 + K εs) e^(1 + v̄ + K εs)] N_m^β`. -/
theorem cs_ampLand (S : SkeletonReadout) (P : DesignParams) (W : StageWindows) (L : StageLetters)
    (N1 εs : ℝ) {m : ℕ} (hm : 1 ≤ m) (hN : 0 < N P N1 m) (hεs : 0 ≤ εs)
    (hkR : 0 ≤ L.kRhoLand) (hkG : 0 ≤ L.kGain) {K : ℝ} (hK : L.kRhoLand + L.kGain ≤ K)
    (hζ : S.zeta m (S.tB m) ≠ 0)
    (hρ : -(L.kRhoLand * εs) ≤ S.rho m (S.tB m) ∧
      S.rho m (S.tB m) ≤ Real.log (3 / 2) + L.kRhoLand * εs)
    (hP : Real.exp (1 + I0 - L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8) ≤ S.Pamp m (S.tB m) ∧
      S.Pamp m (S.tB m) ≤ Real.exp (1 + W.vbar + L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8)) :
    (1 - K * εs) * Real.exp (1 + I0) * N P N1 m ^ beta ≤ S.Aamp P N1 m (S.tB m) ∧
      S.Aamp P N1 m (S.tB m) ≤
        (3 / 2 + K * εs) * Real.exp (1 + W.vbar + K * εs) * N P N1 m ^ beta := by
  have hA : S.Aamp P N1 m (S.tB m) = N P N1 m * ‖S.zeta m (S.tB m)‖ * S.Pamp m (S.tB m) := by
    unfold SkeletonReadout.Aamp; rw [ite_eq_right (by omega)]
  have hn : 0 < ‖S.zeta m (S.tB m)‖ := norm_pos_iff.2 hζ
  have hχ : Real.exp (-(L.kRhoLand * εs)) ≤ ‖S.zeta m (S.tB m)‖ ∧
      ‖S.zeta m (S.tB m)‖ ≤ 3 / 2 * Real.exp (L.kRhoLand * εs) := by
    have e : ‖S.zeta m (S.tB m)‖ = Real.exp (S.rho m (S.tB m)) := by
      unfold SkeletonReadout.rho; rw [Real.exp_log hn]
    rw [e, show (3 / 2 : ℝ) * Real.exp (L.kRhoLand * εs) =
        Real.exp (Real.log (3 / 2) + L.kRhoLand * εs) by
      rw [Real.exp_add, Real.exp_log (by norm_num)]]
    exact ⟨Real.exp_le_exp.2 hρ.1, Real.exp_le_exp.2 hρ.2⟩
  have hQ : 0 < N P N1 m ^ (-(7 : ℝ) / 8) := Real.rpow_pos_of_pos hN _
  have hNQ : N P N1 m * N P N1 m ^ (-(7 : ℝ) / 8) = N P N1 m ^ beta := by
    rw [← Real.rpow_one_add' hN.le (by norm_num : (1 : ℝ) + -(7 : ℝ) / 8 ≠ 0)]
    norm_num [beta]
  have hP' : Real.exp (1 + I0 - L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8) ≤ S.Pamp m (S.tB m) ∧
      S.Pamp m (S.tB m) ≤ Real.exp ((1 + W.vbar) + L.kGain * εs) * N P N1 m ^ (-(7 : ℝ) / 8) :=
    hP
  have h := cs_amp_core (c := 1 + I0) (d := 1 + W.vbar) hN hQ hεs hkR hkG hK hχ hP'
  rw [hA, ← hNQ, show 1 + W.vbar + K * εs = (1 + W.vbar) + K * εs by ring]
  exact h

/-- The older layers are small at landing: if consecutive scales separate by `εs`, `A_0 ≤ εs² σ_1²`,
each landed amplitude is at most `3/2 σ_i²`, and the previous clock is `εs²` below the floor
`c_Σ N_m^β ≤ A_m`, then `Σ_{i < m} A_i ≤ K εs A_m` for `K ≥ 2`. -/
theorem cs_oldSum (S : SkeletonReadout) (P : DesignParams) (W : StageWindows) (N1 εs : ℝ)
    {m : ℕ} (hm : 2 ≤ m) (hεs : 0 ≤ εs) (hεh : εs ≤ 1 / 2) {K : ℝ} (hK : 2 ≤ K)
    (hσpos : ∀ i : ℕ, i ≤ m - 1 → 0 ≤ S.sigma i)
    (hsep : ∀ i : ℕ, i + 2 ≤ m → S.sigma i ≤ εs * S.sigma (i + 1))
    (hA0 : P.A0 ≤ εs ^ 2 * S.sigma 1 ^ 2)
    (hAold : ∀ i : ℕ, 1 ≤ i → i ≤ m - 1 → S.Aamp P N1 i (S.tB m) ≤ 3 / 2 * S.sigma i ^ 2)
    (hwin : S.sigma (m - 1) ^ 2 ≤ W.CSig * N P N1 (m - 1) ^ beta)
    (hS7 : W.CSig * N P N1 (m - 1) ^ beta ≤ εs ^ 2 * (W.cSig * N P N1 m ^ beta))
    (hcN : 0 ≤ W.cSig * N P N1 m ^ beta)
    (hfloor : W.cSig * N P N1 m ^ beta ≤ S.Aamp P N1 m (S.tB m)) :
    ∑ i ∈ Finset.range m, S.Aamp P N1 i (S.tB m) ≤ K * εs * S.Aamp P N1 m (S.tB m) := by
  have hsum1 : ∑ i ∈ Finset.range m, S.Aamp P N1 i (S.tB m) ≤
      P.A0 + 3 / 2 * ∑ i ∈ Finset.range m, S.sigma i ^ 2 := by
    have hsplit : ∑ i ∈ Finset.range m, S.Aamp P N1 i (S.tB m) =
        S.Aamp P N1 0 (S.tB m) + ∑ i ∈ Finset.Ico 1 m, S.Aamp P N1 i (S.tB m) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h0 : S.Aamp P N1 0 (S.tB m) = P.A0 := by unfold SkeletonReadout.Aamp; rw [ite_eq_left rfl]
    have hold : ∑ i ∈ Finset.Ico 1 m, S.Aamp P N1 i (S.tB m) ≤
        ∑ i ∈ Finset.Ico 1 m, 3 / 2 * S.sigma i ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ hAold i (Finset.mem_Ico.1 hi).1 (by
        have := (Finset.mem_Ico.1 hi).2; omega)
    have hmono : ∑ i ∈ Finset.Ico 1 m, 3 / 2 * S.sigma i ^ 2 ≤
        3 / 2 * ∑ i ∈ Finset.range m, S.sigma i ^ 2 := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega) (fun i _ _ ↦ sq_nonneg _)
    rw [hsplit, h0]; linarith
  have hgeo := Skeleton.StageAux.ClockOldAmps.sum_sq_le hεs hεh m (by omega)
    (fun i hi ↦ hsep i hi) (fun i hi ↦ hσpos i (by omega))
  have hσ1 : S.sigma 1 ^ 2 ≤ ∑ i ∈ Finset.range m, S.sigma i ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ S.sigma i ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hε2 : εs ^ 2 ≤ 1 / 4 := by nlinarith
  have hA : 0 ≤ S.Aamp P N1 m (S.tB m) := hcN.trans hfloor
  have hchain : ∑ i ∈ Finset.range m, S.sigma i ^ 2 ≤ 4 / 3 * (εs ^ 2 * S.Aamp P N1 m (S.tB m)) :=
    by
    refine hgeo.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact hwin.trans (hS7.trans (mul_le_mul_of_nonneg_left hfloor (sq_nonneg _)))
  calc ∑ i ∈ Finset.range m, S.Aamp P N1 i (S.tB m)
      ≤ P.A0 + 3 / 2 * ∑ i ∈ Finset.range m, S.sigma i ^ 2 := hsum1
    _ ≤ (εs ^ 2 + 3 / 2) * ∑ i ∈ Finset.range m, S.sigma i ^ 2 := by nlinarith
    _ ≤ (εs ^ 2 + 3 / 2) * (4 / 3 * (εs ^ 2 * S.Aamp P N1 m (S.tB m))) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ ≤ K * εs * S.Aamp P N1 m (S.tB m) := by nlinarith [mul_nonneg hεs hA]

/-- Sum of the tilts from stage `q0` to `n`: at most `(1 + εs) s_{q0}`, by the tail family
`SchedS4`. -/
theorem cs_tilt_tail_le {εs : ℝ} {s : ℕ → ℝ} {m q0 n : ℕ} (hS4 : SchedS4 εs s m) (h1 : 1 ≤ q0)
    (hq : q0 ≤ n) (hn : n ≤ m) :
    (∑ q ∈ Finset.Icc q0 n, s q) ≤ (1 + εs) * s q0 := by
  have hsplit : Finset.Icc q0 n = insert q0 (Finset.Ioc q0 n) := by grind
  rw [hsplit, Finset.sum_insert (by simp)]
  have := hS4 q0 n h1 hq hn
  linarith

end AffineCore.Construction.StageAnalysis.ClockStepAux
