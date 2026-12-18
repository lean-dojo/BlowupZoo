/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Complex.ExponentialBounds

public import AffineCore.Gauge.Statement.TimeRegularity.CrossStage
import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Skeleton.Framework.StageAux.ScheduleItemsS2c
import AffineCore.Gauge.Proofs.TimeRegularity.ClockSums
import AffineCore.Skeleton.Proofs.ScheduleFactsClosed
import CAS.CEGA
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lemma 4.18 (a): the steering sums

The steering sum `∑_l ϖ_l X_l^b` of order `1 ≤ b ≤ Q_m` converges and is at most `c_Q^b Π_m^b`, with
the rate `X_l = Λ_l Γ_l` and the weight `ϖ_l`, and its terms with `l ≥ 3` decay like a negative
power of `σ_{l-2}` (`SteeringSumsStatement.proof`). The constant is bounded by
`2 (q₀ + 3)^12 ζ_hi e^(G_hi - G_lo/2) + c_Λ Λ₁ s_* + 3`, which is why the Theorem A letter `c_Q` is
chosen at least that large.

The terms are bounded through the growth of the tower: `σ_{l-1}` is at least `e^(log N_{l-1}/16)` up
to a constant while `σ_{l-2}` and the log gain are much smaller, so each term is at most
`e^(-x_l/64)` with `x_l` growing by at least `64` per stage, and the tail sums like a geometric
series (`summable_tail_of_le_exp_neg`).
-/

public section

noncomputable section

namespace AffineCore.TimeRegularity

namespace SteeringSumsStatement

open Real StageAnalysis

open TimeRegularity

/-- For `l ≥ 2` the weight is `ϖ_l = L_l (L_l σ_{l-2} / σ_{l-1})`, with `L_l` the log gain. -/
private theorem steerWeight_eq_logGain_mul (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {l : ℕ}
    (hl : 2 ≤ l) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) l =
      logGain P N1 k l * (logGain P N1 k l * S.sigma (l - 2) / S.sigma (l - 1)) := by
  unfold steerWeight SkeletonReadout.varpi tiltAmplitude stageTilt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For `l ≥ 2` the rate is `X_l = L_l σ_{l-1} sin(L_l σ_{l-2} / σ_{l-1})`. -/
private theorem rateX_eq_logGain_mul (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {l : ℕ}
    (hl : 2 ≤ l) :
    rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l =
      logGain P N1 k l *
        (S.sigma (l - 1) * Real.sin (logGain P N1 k l * S.sigma (l - 2) / S.sigma (l - 1))) := by
  unfold rateX SkeletonReadout.Lam SkeletonReadout.Gam steerRate stageRate stageTilt
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The rate is at most `L_l² σ_{l-2}`, by `sin x ≤ x`. -/
private theorem rateX_le_logGain_sq_mul (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {l : ℕ}
    (hl : 2 ≤ l) (hL : 0 ≤ logGain P N1 k l) (h2 : 0 ≤ S.sigma (l - 2)) (h1 : 0 < S.sigma (l - 1)) :
    rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ≤
      logGain P N1 k l ^ 2 * S.sigma (l - 2) := by
  rw [rateX_eq_logGain_mul P N1 k S hl]
  have hs : 0 ≤ logGain P N1 k l * S.sigma (l - 2) / S.sigma (l - 1) :=
    div_nonneg (mul_nonneg hL h2) h1.le
  calc logGain P N1 k l * (S.sigma (l - 1) *
      Real.sin (logGain P N1 k l * S.sigma (l - 2) / S.sigma (l - 1)))
      ≤ logGain P N1 k l * (S.sigma (l - 1) *
        (logGain P N1 k l * S.sigma (l - 2) / S.sigma (l - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sin_le hs) h1.le) hL
    _ = logGain P N1 k l ^ 2 * S.sigma (l - 2) := by grind

/-- The weight `ϖ_l` is nonnegative for `l ≥ 2`. -/
private theorem steerWeight_nonneg (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    {l : ℕ} (hl : 2 ≤ l) (hL : 0 ≤ logGain P N1 k l) (h2 : 0 ≤ S.sigma (l - 2))
    (h1 : 0 < S.sigma (l - 1)) :
    0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) l := by
  rw [steerWeight_eq_logGain_mul P N1 k S hl]
  exact mul_nonneg hL (div_nonneg (mul_nonneg hL h2) h1.le)

/-- Each term satisfies `ϖ_l X_l^b ≤ L_l^(2b+2) σ_{l-2}^(b+1) / σ_{l-1}`. -/
private theorem steerWeight_mul_rateX_pow_le (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) {l : ℕ} (hl : 2 ≤ l) (hL : 0 ≤ logGain P N1 k l)
    (h2 : 0 ≤ S.sigma (l - 2)) (h1 : 0 < S.sigma (l - 1))
    (hX : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l) (b : ℕ) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) l ^ b ≤
      logGain P N1 k l ^ (2 * b + 2) * S.sigma (l - 2) ^ (b + 1) / S.sigma (l - 1) := by
  have hw := steerWeight_nonneg P N1 k S hl hL h2 h1
  have hXle := rateX_le_logGain_sq_mul P N1 k S hl hL h2 h1
  calc steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
        (SkeletonReadout.Lam P N1 k) l ^ b
      ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) l *
        (logGain P N1 k l ^ 2 * S.sigma (l - 2)) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX hXle b) hw
    _ = logGain P N1 k l ^ (2 * b + 2) * S.sigma (l - 2) ^ (b + 1) / S.sigma (l - 1) := by
        rw [steerWeight_eq_logGain_mul P N1 k S hl]
        field_simp
        ring

/-- The decay estimate in abstract form: with `x = log N_{l-2}`, `σ_{l-2} ≤ A e^(x/16)`,
`σ_{l-1} ≥ a e^(Qx/16)`, `L ≤ x^4` and `x` large against `log A`, `log a`, `Q` and `log x`, the term
times `σ_{l-2}^θ` is at most `e^(-x/64)`. -/
private theorem div_mul_rpow_le_exp_neg {x Q Lg s2 s1 a A θ : ℝ} {b : ℕ}
    (hx0 : 0 < x) (hy : 1 ≤ Real.log x) (hQ : 1 ≤ Q) (hθ : 0 ≤ θ)
    (hbQ : (b : ℝ) + 1 + θ + 1 / 2 ≤ Q)
    (ha : 0 < a) (hA : 0 < A) (hL0 : 0 ≤ Lg) (hL : Lg ≤ x ^ 4)
    (hs2 : 0 < s2) (hs2A : s2 ≤ A * Real.exp (x / 16)) (hs1 : a * Real.exp (Q * x / 16) ≤ s1)
    (hbig : 2 ^ 9 * (1 + |Real.log A| + |Real.log a|) * Q * Real.log x ≤ x) :
    Lg ^ (2 * b + 2) * s2 ^ (b + 1) / s1 * s2 ^ θ ≤ Real.exp (-(x / 64)) := by
  set y := Real.log x with hy_def
  have hxexp : Real.exp y = x := Real.exp_log hx0
  have hs1pos : 0 < s1 := lt_of_lt_of_le (by positivity) hs1
  have hp0 : 0 ≤ (b : ℝ) + 1 + θ := by positivity
  have hs2pow : s2 ^ (b + 1) * s2 ^ θ = s2 ^ ((b : ℝ) + 1 + θ) := by
    rw [← Real.rpow_natCast s2 (b + 1), ← Real.rpow_add hs2]
    push_cast
    ring_nf
  have step1 : Lg ^ (2 * b + 2) * s2 ^ (b + 1) / s1 * s2 ^ θ =
      Lg ^ (2 * b + 2) * s2 ^ ((b : ℝ) + 1 + θ) / s1 := by
    grind
  rw [step1, div_le_iff₀ hs1pos]
  have hLg : Lg ^ (2 * b + 2) ≤ Real.exp ((8 * b + 8) * y) := by
    calc Lg ^ (2 * b + 2) ≤ (x ^ 4) ^ (2 * b + 2) := pow_le_pow_left₀ hL0 hL _
      _ = Real.exp ((8 * b + 8) * y) := by
          rw [← hxexp, ← exp_natCast_mul, ← exp_natCast_mul]
          congr 1
          push_cast
          ring
  have hs2p : s2 ^ ((b : ℝ) + 1 + θ) ≤ Real.exp (((b : ℝ) + 1 + θ) * (Real.log A + x / 16)) := by
    calc s2 ^ ((b : ℝ) + 1 + θ) ≤ (A * Real.exp (x / 16)) ^ ((b : ℝ) + 1 + θ) :=
          Real.rpow_le_rpow hs2.le hs2A hp0
      _ = Real.exp (((b : ℝ) + 1 + θ) * (Real.log A + x / 16)) := by
          rw [Real.rpow_def_of_pos (by positivity),
              Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
          ring_nf
  have hs1e : Real.exp (Real.log a + Q * x / 16) ≤ s1 := by
    rw [Real.exp_add, Real.exp_log ha]; exact hs1
  have hnum : Lg ^ (2 * b + 2) * s2 ^ ((b : ℝ) + 1 + θ) ≤
      Real.exp ((8 * b + 8) * y) * Real.exp (((b : ℝ) + 1 + θ) * (Real.log A + x / 16)) :=
    mul_le_mul hLg hs2p (Real.rpow_nonneg hs2.le _) (Real.exp_pos _).le
  have hb1 : (b : ℝ) + 1 ≤ Q := by linarith
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have f1 : (8 * b + 8) * y ≤ 8 * (Q * y) := by
    have : (8 * (b : ℝ) + 8) * y ≤ (8 * Q) * y := mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith [this, show (8 * Q) * y = 8 * (Q * y) by ring]
  have f2 : ((b : ℝ) + 1 + θ) * Real.log A ≤ Q * |Real.log A| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hp0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have f3 : ((b : ℝ) + 1 + θ) * (x / 16) ≤ Q * x / 16 - x / 32 := by
    have : ((b : ℝ) + 1 + θ) * (x / 16) ≤ (Q - 1 / 2) * (x / 16) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [this, show (Q - 1 / 2) * (x / 16) = Q * x / 16 - x / 32 by ring]
  have f4 : -|Real.log a| ≤ Real.log a := neg_abs_le _
  have hQy : 1 ≤ Q * y := one_le_mul_of_one_le_of_one_le hQ hy
  have f5 : Q * |Real.log A| ≤ Q * y * |Real.log A| := by
    have : Q * |Real.log A| * 1 ≤ Q * |Real.log A| * y :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg (by linarith) (abs_nonneg _))
    linarith
  have f6 : |Real.log a| ≤ Q * y * |Real.log a| := by
    have : 1 * |Real.log a| ≤ Q * y * |Real.log a| := mul_le_mul_of_nonneg_right hQy (abs_nonneg _)
    linarith
  have e1 : (2 : ℝ) ^ 9 * (1 + |Real.log A| + |Real.log a|) * Q * y =
      512 * (Q * y) + 512 * (Q * y * |Real.log A|) + 512 * (Q * y * |Real.log a|) := by ring
  rw [e1] at hbig
  have key : (8 * b + 8) * y + ((b : ℝ) + 1 + θ) * (Real.log A + x / 16) ≤
      -(x / 64) + (Real.log a + Q * x / 16) := by
    have hsplit : ((b : ℝ) + 1 + θ) * (Real.log A + x / 16) =
        ((b : ℝ) + 1 + θ) * Real.log A + ((b : ℝ) + 1 + θ) * (x / 16) := by ring
    have f7 : 0 ≤ Q * |Real.log A| := mul_nonneg (by linarith) (abs_nonneg _)
    have f8 : 0 ≤ |Real.log a| := abs_nonneg _
    rw [hsplit]
    linarith [f1, f2, f3, f4, f5, f6, f7, f8, hbig]
  calc Lg ^ (2 * b + 2) * s2 ^ ((b : ℝ) + 1 + θ)
      ≤ Real.exp ((8 * b + 8) * y) * Real.exp (((b : ℝ) + 1 + θ) * (Real.log A + x / 16)) := hnum
    _ = Real.exp ((8 * b + 8) * y + ((b : ℝ) + 1 + θ) * (Real.log A + x / 16)) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(x / 64) + (Real.log a + Q * x / 16)) := Real.exp_le_exp.2 key
    _ = Real.exp (-(x / 64)) * Real.exp (Real.log a + Q * x / 16) := Real.exp_add _ _
    _ ≤ Real.exp (-(x / 64)) * s1 := mul_le_mul_of_nonneg_left hs1e (Real.exp_pos _).le

/-- The decay estimate at stage `l ≥ 3` in the readout's quantities. -/
private theorem steerWeight_mul_rateX_pow_mul_rpow_le_exp_neg (P : DesignParams) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) {l b : ℕ} {θ a A : ℝ} (hl : 3 ≤ l)
    (hx0 : 0 < Real.log (N P N1 (l - 2))) (hy : 1 ≤ Real.log (Real.log (N P N1 (l - 2))))
    (hQx : (Q P l : ℝ) ≤ Real.log (N P N1 (l - 2)))
    (hbig : 2 ^ 9 * (1 + |Real.log A| + |Real.log a|) * (Q P (l - 1) : ℝ) *
      Real.log (Real.log (N P N1 (l - 2))) ≤ Real.log (N P N1 (l - 2)))
    (hlogsucc : Real.log (N P N1 (l - 1)) = (Q P (l - 1) : ℝ) * Real.log (N P N1 (l - 2)))
    (hL0 : 0 ≤ logGain P N1 k l)
    (hL : logGain P N1 k l ≤ (Q P l : ℝ) ^ 2 * Real.log (N P N1 (l - 1)))
    (ha : 0 < a) (hA : 0 < A) (hs2 : 0 < S.sigma (l - 2))
    (hs2A : S.sigma (l - 2) ≤ A * Real.exp (Real.log (N P N1 (l - 2)) / 16))
    (hs1 : a * Real.exp (Real.log (N P N1 (l - 1)) / 16) ≤ S.sigma (l - 1))
    (hX : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l) (hθ : 0 ≤ θ)
    (hbQ : (b : ℝ) + 1 + θ + 1 / 2 ≤ (Q P (l - 1) : ℝ)) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) l ^ b *
        S.sigma (l - 2) ^ θ ≤ Real.exp (-(Real.log (N P N1 (l - 2)) / 64)) := by
  set x := Real.log (N P N1 (l - 2)) with hx_def
  have hs1pos : 0 < S.sigma (l - 1) := lt_of_lt_of_le (by positivity) hs1
  have hQ1 : (1 : ℝ) ≤ (Q P (l - 1) : ℝ) := by linarith
  have hQQ : ((Q P (l - 1) : ℕ) : ℝ) ≤ (Q P l : ℝ) := by
    have : Q P (l - 1) ≤ Q P l := by unfold Q; omega
    exact_mod_cast this
  have hQx' : (Q P (l - 1) : ℝ) ≤ x := hQQ.trans hQx
  have hx1 : 1 ≤ x := hQ1.trans hQx'
  have hLx : logGain P N1 k l ≤ x ^ 4 := by
    rw [hlogsucc] at hL
    have h0Q : 0 ≤ (Q P l : ℝ) := by positivity
    calc logGain P N1 k l ≤ (Q P l : ℝ) ^ 2 * ((Q P (l - 1) : ℝ) * x) := hL
      _ ≤ x ^ 2 * (x * x) := by
          refine mul_le_mul (pow_le_pow_left₀ h0Q hQx 2)
              (mul_le_mul_of_nonneg_right hQx' (by linarith))
            (mul_nonneg (by linarith) (by linarith)) (by positivity)
      _ = x ^ 4 := by ring
  have hs1' : a * Real.exp ((Q P (l - 1) : ℝ) * x / 16) ≤ S.sigma (l - 1) := by grind
  have hterm := steerWeight_mul_rateX_pow_le P N1 k S (by omega) hL0 hs2.le hs1pos hX b
  have hθpow : 0 ≤ S.sigma (l - 2) ^ θ := Real.rpow_nonneg hs2.le θ
  calc steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
        (SkeletonReadout.Lam P N1 k) l ^ b *
        S.sigma (l - 2) ^ θ
      ≤ logGain P N1 k l ^ (2 * b + 2) * S.sigma (l - 2) ^ (b + 1) / S.sigma (l - 1) *
        S.sigma (l - 2) ^ θ :=
        mul_le_mul_of_nonneg_right hterm hθpow
    _ ≤ Real.exp (-(x / 64)) :=
        div_mul_rpow_le_exp_neg (hx0) hy hQ1 hθ hbQ ha hA hL0 hLx hs2 hs2A hs1' hbig

/-- For `0 < a ≤ A` and `b ≥ 1`, `A^(b+1) / a ≤ (A² / a)^b`. -/
private theorem pow_succ_div_le_sq_div_pow {a A : ℝ} {b : ℕ} (ha : 0 < a) (haA : a ≤ A)
    (hb : 1 ≤ b) :
    A ^ (b + 1) / a ≤ (A ^ 2 / a) ^ b := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have hA : 0 < A := lt_of_lt_of_le ha haA
  rw [div_pow, div_le_div_iff₀ ha (pow_pos ha _)]
  have h1 : a ^ b' ≤ A ^ b' := pow_le_pow_left₀ ha.le haA b'
  calc A ^ (b' + 1 + 1) * a ^ (b' + 1) = (A ^ (b' + 2) * a) * a ^ b' := by ring
    _ ≤ (A ^ (b' + 2) * a) * A ^ b' := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (A ^ 2) ^ (b' + 1) * a := by ring

/-- The bound on the terms of the middle stages:
`L^(2b+2) σ_{l-2}^(b+1) / σ_{l-1} ≤ (q₃^12 A²/a)^b y^(10b)`. -/
private theorem middle_stage_term_le {y Qn Qm2 q3 mR Lg s2 s1 a A : ℝ} {b : ℕ} (hb : 1 ≤ b)
    (hy : 1 ≤ y) (hbQ : (b : ℝ) + 1 ≤ Qn) (ha : 0 < a) (haA : a ≤ A) (hL0 : 0 ≤ Lg)
    (hL : Lg ≤ Qm2 ^ 3 * y) (hQm2 : 1 ≤ Qm2) (hQq : Qm2 ≤ q3 * mR) (hq3 : 0 ≤ q3) (hm : mR ^ 2 ≤ y)
    (hs2 : 0 < s2) (hs2A : s2 ≤ A * Real.exp (y / 16)) (hs1 : a * Real.exp (Qn * y / 16) ≤ s1) :
    Lg ^ (2 * b + 2) * s2 ^ (b + 1) / s1 ≤ (q3 ^ 12 * (A ^ 2 / a)) ^ b * y ^ (10 * b) := by
  have hA : 0 < A := lt_of_lt_of_le ha haA
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have hs1pos : 0 < s1 := lt_of_lt_of_le (by positivity) hs1
  have hexp : s2 ^ (b + 1) ≤ A ^ (b + 1) * Real.exp (Qn * y / 16) := by
    calc s2 ^ (b + 1) ≤ (A * Real.exp (y / 16)) ^ (b + 1) := pow_le_pow_left₀ hs2.le hs2A _
      _ = A ^ (b + 1) * Real.exp ((b + 1 : ℕ) * (y / 16)) := by rw [mul_pow, ← exp_natCast_mul]
      _ ≤ A ^ (b + 1) * Real.exp (Qn * y / 16) := by cas
  have hfrac : s2 ^ (b + 1) / s1 ≤ A ^ (b + 1) / a := by
    rw [div_le_div_iff₀ hs1pos ha]
    calc s2 ^ (b + 1) * a ≤ (A ^ (b + 1) * Real.exp (Qn * y / 16)) * a :=
          mul_le_mul_of_nonneg_right hexp ha.le
      _ = A ^ (b + 1) * (a * Real.exp (Qn * y / 16)) := by ring
      _ ≤ A ^ (b + 1) * s1 := mul_le_mul_of_nonneg_left hs1 (pow_nonneg hA.le _)
  have hclock : s2 ^ (b + 1) / s1 ≤ (A ^ 2 / a) ^ b := hfrac.trans
      (pow_succ_div_le_sq_div_pow ha haA hb)
  have hLpow : Lg ^ (2 * b + 2) ≤ q3 ^ (12 * b) * y ^ (10 * b) := by
    have h1 : Lg ^ (2 * b + 2) ≤ Qm2 ^ (6 * b + 6) * y ^ (2 * b + 2) := by
      calc Lg ^ (2 * b + 2) ≤ (Qm2 ^ 3 * y) ^ (2 * b + 2) := pow_le_pow_left₀ hL0 hL _
        _ = Qm2 ^ (6 * b + 6) * y ^ (2 * b + 2) := by rw [mul_pow, ← pow_mul]; ring_nf
    have h2 : Qm2 ^ (6 * b + 6) ≤ Qm2 ^ (12 * b) := pow_le_pow_right₀ hQm2 (by omega)
    have h3 : Qm2 ^ (12 * b) ≤ q3 ^ (12 * b) * y ^ (6 * b) := by
      calc Qm2 ^ (12 * b) ≤ (q3 * mR) ^ (12 * b) := pow_le_pow_left₀ (zero_le_one.trans hQm2) hQq _
        _ = q3 ^ (12 * b) * (mR ^ 2) ^ (6 * b) := by rw [mul_pow, ← pow_mul]; ring_nf
        _ ≤ q3 ^ (12 * b) * y ^ (6 * b) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hm _) (pow_nonneg hq3 _)
    have h4 : y ^ (6 * b) * y ^ (2 * b + 2) ≤ y ^ (10 * b) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hy (by omega)
    calc Lg ^ (2 * b + 2) ≤ Qm2 ^ (6 * b + 6) * y ^ (2 * b + 2) := h1
      _ ≤ (q3 ^ (12 * b) * y ^ (6 * b)) * y ^ (2 * b + 2) :=
          mul_le_mul_of_nonneg_right (h2.trans h3) (pow_nonneg hy0 _)
      _ = q3 ^ (12 * b) * (y ^ (6 * b) * y ^ (2 * b + 2)) := by ring
      _ ≤ q3 ^ (12 * b) * y ^ (10 * b) := mul_le_mul_of_nonneg_left h4 (pow_nonneg hq3 _)
  calc Lg ^ (2 * b + 2) * s2 ^ (b + 1) / s1 = Lg ^ (2 * b + 2) * (s2 ^ (b + 1) / s1) := by ring
    _ ≤ (q3 ^ (12 * b) * y ^ (10 * b)) * (A ^ 2 / a) ^ b :=
        mul_le_mul hLpow hclock (div_nonneg (pow_nonneg hs2.le _) hs1pos.le) (by positivity)
    _ = (q3 ^ 12 * (A ^ 2 / a)) ^ b * y ^ (10 * b) := by rw [mul_pow, ← pow_mul]; ring

/-- In logarithms, `log N_{j+1} = Q_{j+1} log N_j`. -/
private theorem lem418a_log_N_succ' (P : DesignParams) (N1 : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Real.log (N P N1 (j + 1)) = (Q P (j + 1) : ℝ) * Real.log (N P N1 j) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  exact Real.log_pow _ _

/-- One step of the induction along the tower for the ratio `x / log x`. -/
private theorem tower_log_bounds_step {x Q c : ℝ} (hQ : 3 ≤ Q) (hQx : Q ≤ x)
    (hx : Real.exp 1 ≤ x) (hc : 0 ≤ c)
    (h : c * Q ≤ x / Real.log x) : c * (Q + 1) ≤ (Q * x) / Real.log (Q * x) := by
  have hQ0 : 0 < Q := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlogQ : Real.log Q ≤ Real.log x := Real.log_le_log hQ0 hQx
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hlogQx : Real.log (Q * x) = Real.log Q + Real.log x := Real.log_mul hQ0.ne' hx0.ne'
  have hden : Real.log (Q * x) ≤ 2 * Real.log x := by rw [hlogQx]; linarith
  have hden0 : 0 < Real.log (Q * x) := by rw [hlogQx]; linarith
  have hstep : Q / 2 * (x / Real.log x) ≤ Q * x / Real.log (Q * x) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hden0]
    calc Q * x * Real.log (Q * x) ≤ Q * x * (2 * Real.log x) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = Q * x * (2 * Real.log x) := by ring
  have hQQ : Q + 1 ≤ Q / 2 * Q := by nlinarith
  calc c * (Q + 1) ≤ c * (Q / 2 * Q) := mul_le_mul_of_nonneg_left hQQ hc
    _ = Q / 2 * (c * Q) := by ring
    _ ≤ Q / 2 * (x / Real.log x) := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ Q * x / Real.log (Q * x) := hstep

/-- Along the tower, from conditions at `N₁`: `Q_{j+2} ≤ log N_j`, `e ≤ log N_j` and
`c Q_{j+1} ≤ log N_j / log log N_j` for every `j ≥ 1`. -/
private theorem tower_log_bounds (P : DesignParams) (N1 : ℝ) {c : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ P.q0)
    (h1 : (Q P 3 : ℝ) ≤ Real.log N1) (h2 : Real.exp 1 ≤ Real.log N1)
    (h3 : c * (Q P 2 : ℝ) ≤ Real.log N1 / Real.log (Real.log N1)) :
    ∀ j : ℕ, 1 ≤ j →
      (Q P (j + 2) : ℝ) ≤ Real.log (N P N1 j) ∧ Real.exp 1 ≤ Real.log (N P N1 j) ∧
        c * (Q P (j + 1) : ℝ) ≤ Real.log (N P N1 j) / Real.log (Real.log (N P N1 j)) := by
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨h1, h2, h3⟩
    · obtain ⟨i1, i2, i3⟩ := ih hm
      have hrec : Real.log (N P N1 (m + 1)) = (Q P (m + 1) : ℝ) * Real.log (N P N1 m) :=
        lem418a_log_N_succ' P N1 hm
      have hQ1 : (Q P (m + 1) : ℝ) = P.q0 + m + 1 := by unfold Q; push_cast; ring
      have hQ2 : (Q P (m + 2) : ℝ) = P.q0 + m + 2 := by unfold Q; push_cast; ring
      have hQ3 : (Q P (m + 1 + 2) : ℝ) = P.q0 + m + 3 := by unfold Q; push_cast; ring
      have hQ2' : (Q P (m + 1 + 1) : ℝ) = P.q0 + m + 2 := by unfold Q; push_cast; ring
      have hq0 : (1 : ℝ) ≤ P.q0 := by exact_mod_cast hq
      have hx0 : 0 < Real.log (N P N1 m) := lt_of_lt_of_le (Real.exp_pos 1) i2
      refine ⟨?_, ?_, ?_⟩
      · rw [hrec, hQ3]
        rw [hQ2] at i1
        rw [hQ1]
        nlinarith
      · rw [hrec, hQ1]
        nlinarith
      · rw [hrec, hQ2', show (P.q0 : ℝ) + m + 2 = (P.q0 + m + 1) + 1 by ring]
        have hQge : (3 : ℝ) ≤ P.q0 + m + 1 := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        have hQx : (P.q0 : ℝ) + m + 1 ≤ Real.log (N P N1 m) := by rw [hQ2] at i1; linarith
        have i3' : c * ((P.q0 : ℝ) + m + 1) ≤
            Real.log (N P N1 m) / Real.log (Real.log (N P N1 m)) := by
          grind
        have := tower_log_bounds_step hQge hQx i2 hc i3'
        rwa [hQ1]

/-- `N^(β/2) = e^(log N / 16)` for `N > 0`. -/
private theorem rpow_half_beta_eq_exp {Nj : ℝ} (hN : 0 < Nj) :
    Nj ^ (beta / 2) = Real.exp (Real.log Nj / 16) := by
  rw [Real.rpow_def_of_pos hN, beta]; ring_nf

/-- If `x` grows by at least `64` per step from `L0` on, then `x_{l+L0} ≥ x_{L0} + 64 l`. -/
private theorem add_mul_le_of_step {x : ℕ → ℝ} {L0 : ℕ}
    (hgrow : ∀ l, L0 ≤ l → x l + 64 ≤ x (l + 1)) :
    ∀ l : ℕ, x L0 + 64 * l ≤ x (l + L0) := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    have := hgrow (l + L0) (by omega)
    rw [show l + 1 + L0 = l + L0 + 1 by omega]
    push_cast
    linarith

/-- A nonnegative sequence bounded by `e^(-x_l/64)` with `x` growing by `64` per step has a summable
tail with sum at most `2 e^(-x_{L0}/64)`. -/
private theorem summable_tail_of_le_exp_neg {f x : ℕ → ℝ} {L0 : ℕ} (hf0 : ∀ l, 0 ≤ f l)
    (hfx : ∀ l, L0 ≤ l → f l ≤ Real.exp (-(x l / 64)))
    (hgrow : ∀ l, L0 ≤ l → x l + 64 ≤ x (l + 1)) :
    Summable (fun l ↦ f (l + L0)) ∧ ∑' l, f (l + L0) ≤ 2 * Real.exp (-(x L0 / 64)) := by
  set g : ℕ → ℝ := fun l ↦ Real.exp (-(x L0 / 64)) * (1 / 2) ^ l with hg
  have hhalf : Real.exp (-1) ≤ 1 / 2 := by cega
  have hle : ∀ l, f (l + L0) ≤ g l := by
    intro l
    have hacc := add_mul_le_of_step hgrow l
    calc f (l + L0) ≤ Real.exp (-(x (l + L0) / 64)) := hfx _ (by omega)
      _ ≤ Real.exp (-(x L0 / 64) + (-1) * l) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-(x L0 / 64)) * Real.exp (-1) ^ l := by cas
      _ ≤ g l := by
          rw [hg]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.exp_pos _).le hhalf l) (Real.exp_pos _).le
  have hgs : Summable g := by
    rw [hg]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hfs : Summable (fun l ↦ f (l + L0)) :=
    Summable.of_nonneg_of_le (fun l ↦ hf0 _) hle hgs
  refine ⟨hfs, ?_⟩
  calc ∑' l, f (l + L0) ≤ ∑' l, g l := hfs.tsum_le_tsum hle hgs
    _ = Real.exp (-(x L0 / 64)) * ∑' l : ℕ, (1 / 2 : ℝ) ^ l := by rw [hg, tsum_mul_left]
    _ = Real.exp (-(x L0 / 64)) * 2 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 2 * Real.exp (-(x L0 / 64)) := by ring

open TimeRegularity

/-- The finitely many stages `l ≤ M`: if `λ_1 = w₁`, `λ_l ≤ 1` for `2 ≤ l ≤ M` and `∑ X_i^b ≤ Π^b`,
then `∑ λ_l X_l^b ≤ (w₁ + 1) Π^b`. -/
private theorem sum_Icc_mul_pow_le {lam X : ℕ → ℝ} {M b : ℕ} {Pi w1 : ℝ} (hw1 : lam 1 = w1)
    (hw1' : 0 ≤ w1)
    (hlam1 : ∀ l, 2 ≤ l → l ≤ M → lam l ≤ 1)
    (hX0 : ∀ l, 1 ≤ l → l ≤ M → 0 ≤ X l)
    (hsum : (∑ i ∈ Finset.Icc 1 M, X i ^ b) ≤ Pi ^ b) :
    (∑ l ∈ Finset.Icc 1 M, lam l * X l ^ b) ≤ (w1 + 1) * Pi ^ b := by
  have hterm : ∀ l ∈ Finset.Icc 1 M, lam l * X l ^ b ≤ (w1 + 1) * X l ^ b := by
    intro l hl
    obtain ⟨hl1, hlM⟩ := Finset.mem_Icc.1 hl
    have hXb : 0 ≤ X l ^ b := pow_nonneg (hX0 l hl1 hlM) b
    refine mul_le_mul_of_nonneg_right ?_ hXb
    rcases Nat.lt_or_ge l 2 with h1 | h2
    · have : l = 1 := by omega
      subst this; rw [hw1]; linarith
    · exact (hlam1 l h2 hlM).trans (by linarith)
  calc (∑ l ∈ Finset.Icc 1 M, lam l * X l ^ b) ≤ ∑ l ∈ Finset.Icc 1 M, (w1 + 1) * X l ^ b :=
        Finset.sum_le_sum hterm
    _ = (w1 + 1) * ∑ l ∈ Finset.Icc 1 M, X l ^ b := by rw [Finset.mul_sum]
    _ ≤ (w1 + 1) * Pi ^ b := mul_le_mul_of_nonneg_left hsum (by linarith)

/-- A series whose tail from `L0` is summable is summable and splits into a finite head and the
tail. -/
private theorem tsum_split_of_summable_tail {f : ℕ → ℝ} {L0 : ℕ}
    (h : Summable (fun l ↦ f (l + L0))) :
    Summable f ∧ (∑' l, f l) = (∑ l ∈ Finset.range L0, f l) + ∑' l, f (l + L0) := by
  have hf : Summable f := (summable_nat_add_iff L0).1 h
  exact ⟨hf, (hf.sum_add_tsum_nat_add L0).symm⟩

/-- The cross term of stage `0` is zero. -/
private theorem crossTerm_zero (lamStar X : ℕ → ℝ) (k : ℕ) :
    crossTerm lamStar X k 0 = 0 := by rfl

/-- The cross term of a stage `l ≥ 1` is `λ*_l X_l^k`. -/
private theorem crossTerm_of_one_le (lamStar X : ℕ → ℝ) (k : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    crossTerm lamStar X k l = lamStar l * X l ^ k := by
  unfold crossTerm; rw [ite_eq_left hl]

/-- The partial sums of the cross terms up to `M` are `∑_{1 ≤ l ≤ M} λ*_l X_l^k`. -/
private theorem sum_range_crossTerm (lamStar X : ℕ → ℝ) (k M : ℕ) :
    (∑ l ∈ Finset.range (M + 1), crossTerm lamStar X k l) = ∑ l ∈ Finset.Icc 1 M,
      lamStar l * X l ^ k := by
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by grind
  rw [hsplit, Finset.sum_insert (by simp), crossTerm_zero, zero_add]
  exact Finset.sum_congr rfl fun l hl ↦ crossTerm_of_one_le lamStar X k (Finset.mem_Icc.1 hl).1

open StageAnalysis

/-- For `y > 1`, `√y / 2 ≤ y / log y`. -/
private theorem sqrt_div_two_le_div_log {y : ℝ} (hy : 1 < y) : Real.sqrt y / 2 ≤ y /
    Real.log y := by
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hlog : Real.log y ≤ 2 * Real.sqrt y := by
    have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
    have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy0.le
    linarith
  have hlogpos : 0 < Real.log y := Real.log_pos hy
  have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  have heq : Real.sqrt y / 2 = y / (2 * Real.sqrt y) := by grind
  calc Real.sqrt y / 2 = y / (2 * Real.sqrt y) := heq
    _ ≤ y / Real.log y := div_le_div_of_nonneg_left hy0.le hlogpos hlog

/-- For `u ≥ 0`, `v ≥ 1` and `b ≥ 1`, `u^b + v ≤ (u + v)^b`. -/
private theorem pow_add_le_add_pow {u v : ℝ} {b : ℕ} (hu : 0 ≤ u) (hv : 1 ≤ v) (hb : 1 ≤ b) :
    u ^ b + v ≤ (u + v) ^ b := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have h1 : u ^ b' ≤ (u + v) ^ b' := pow_le_pow_left₀ hu (by linarith) b'
  have h2 : 1 ≤ (u + v) ^ b' := one_le_pow₀ (by linarith)
  calc u ^ (b' + 1) + v = u * u ^ b' + v * 1 := by ring
    _ ≤ u * (u + v) ^ b' + v * (u + v) ^ b' :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = (u + v) ^ (b' + 1) := by ring

/-- The weight of the first stage is `c_Λ Λ₁ s_*`. -/
private theorem steerWeight_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) 1 = P.cLam * P.Lambda1 * P.sStar := by rfl

/-- For an admissible design, `N₀ ≥ 1`. -/
private theorem one_le_N_zero (P : DesignParams) (N1 : ℝ) (hP : P.Admissible) :
    1 ≤ N P N1 0 := by
  change (1 : ℝ) ≤ P.N0
  unfold DesignParams.N0 datumN0
  have h : 0 < Real.sqrt P.A0 / 2 := by
    have := Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0); positivity
  have : 1 ≤ ⌈Real.sqrt P.A0 / 2⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact_mod_cast this

/-- The gauge `Π_m` is nonnegative. -/
theorem gaugePi_nonneg (P : DesignParams) (N1 : ℝ) (m : ℕ) : 0 ≤ gaugePi P N1 m := by
  cases m with
  | zero => exact le_rfl
  | succ m' =>
    rw [Skeleton.StageAux.ScheduleItemsS2c.gaugePi_succ]
    exact mul_nonneg (by positivity) (by positivity)

/-- The middle stage `m + 2` of the steering sum of order `b ≤ Q_m` is at most
`(q₃^12 A² / a)^b Π_m^b`. -/
private theorem steeringSum_mid_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hP : P.Admissible) (hS : ReadoutFacts W P ε N1 k S)
    {a A q3 : ℝ} (ha : 0 < a) (haA : a ≤ A) (hq3_def : q3 = (P.q0 : ℝ) + 3) {m b : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (hbQ : b ≤ Q P m) (hN1lt : ∀ j, 1 ≤ j → 1 < N P N1 j)
    (hym : ((m : ℕ) : ℝ) ^ 2 ≤ Real.log (N P N1 m))
    (hL3m : (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 2 - 1)) ∧
      logGain P N1 k (m + 2) ≤ (Q P (m + 2) : ℝ) ^ 2 * Real.log (N P N1 (m + 2 - 1)))
    (hL0 : 0 < logGain P N1 k (m + 2))
    (hX0 : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (m + 2))
    (hsigU : S.sigma m ≤ A * Real.exp (Real.log (N P N1 m) / 16))
    (hsigL : a * Real.exp (Real.log (N P N1 (m + 1)) / 16) ≤ S.sigma (m + 1)) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) (m + 2) *
        rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (m + 2) ^ b ≤
      (q3 ^ 12 * (A ^ 2 / a)) ^ b * gaugePi P N1 m ^ b := by
  have hq3 : 0 ≤ q3 := by rw [hq3_def]; positivity
  have hterm := steerWeight_mul_rateX_pow_le P N1 k S (l := m + 2) (by omega)
    hL0.le (hS.sigma_pos _).le (hS.sigma_pos _) hX0 b
  rw [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega] at hterm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hy1 : 1 ≤ Real.log (N P N1 m) := le_trans (by cas) hym
  have hsucc : Real.log (N P N1 (m + 1)) = (Q P (m + 1) : ℝ) * Real.log (N P N1 m) :=
    lem418a_log_N_succ' P N1 hm
  rw [show m + 2 - 1 = m + 1 from by omega] at hL3m
  have hL : logGain P N1 k (m + 2) ≤ (Q P (m + 2) : ℝ) ^ 3 * Real.log (N P N1 m) := by
    have hQQ : ((Q P (m + 1)) : ℝ) ≤ (Q P (m + 2) : ℝ) := by
      have : Q P (m + 1) ≤ Q P (m + 2) := by unfold Q; omega
      exact_mod_cast this
    calc logGain P N1 k (m + 2) ≤ (Q P (m + 2) : ℝ) ^ 2 * Real.log (N P N1 (m + 1)) := hL3m.2
      _ = (Q P (m + 2) : ℝ) ^ 2 * ((Q P (m + 1) : ℝ) * Real.log (N P N1 m)) := by rw [hsucc]
      _ ≤ (Q P (m + 2) : ℝ) ^ 2 * ((Q P (m + 2) : ℝ) * Real.log (N P N1 m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQQ (by linarith))
            (by positivity)
      _ = (Q P (m + 2) : ℝ) ^ 3 * Real.log (N P N1 m) := by ring
  have hQm2 : (1 : ℝ) ≤ (Q P (m + 2) : ℝ) := by
    have : 1 ≤ Q P (m + 2) := by unfold Q; omega
    exact_mod_cast this
  have hQq : (Q P (m + 2) : ℝ) ≤ q3 * (m : ℝ) := by
    have e : (Q P (m + 2) : ℝ) = (P.q0 : ℝ) + (m : ℝ) + 2 := by unfold Q; push_cast; ring
    have e2 : q3 * (m : ℝ) = (P.q0 : ℝ) * (m : ℝ) + 3 * (m : ℝ) := by rw [hq3_def]; ring
    have hqm : (P.q0 : ℝ) * 1 ≤ (P.q0 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm1 (by positivity)
    rw [e, e2]; linarith
  have hbQ' : (b : ℝ) + 1 ≤ (Q P (m + 1) : ℝ) := by
    have : b + 1 ≤ Q P (m + 1) := by unfold Q at hbQ ⊢; omega
    exact_mod_cast this
  have hs1 : a * Real.exp ((Q P (m + 1) : ℝ) * Real.log (N P N1 m) / 16) ≤ S.sigma (m + 1) := by
    have := hsigL; rwa [hsucc] at this
  have hmid0 := middle_stage_term_le hb hy1 hbQ' ha haA hL0.le hL
    hQm2 hQq hq3 hym (hS.sigma_pos _) hsigU hs1
  have hyPi : Real.log (N P N1 m) ^ 10 ≤ gaugePi P N1 m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Skeleton.StageAux.ScheduleItemsS2c.gaugePi_succ]
    have hN : 1 ≤ N P N1 m' := by
      rcases Nat.eq_zero_or_pos m' with h | h
      · subst h; exact one_le_N_zero P N1 hP
      · exact (hN1lt m' h).le
    have h4 : 1 ≤ N P N1 m' ^ 4 := one_le_pow₀ hN
    have h10 : 0 ≤ Real.log (N P N1 (m' + 1)) ^ 10 := pow_nonneg (zero_le_one.trans hy1) 10
    calc Real.log (N P N1 (m' + 1)) ^ 10 =
          1 * Real.log (N P N1 (m' + 1)) ^ 10 := (one_mul _).symm
      _ ≤ N P N1 m' ^ 4 * Real.log (N P N1 (m' + 1)) ^ 10 := mul_le_mul_of_nonneg_right h4 h10
  calc steerWeight P.cLam P.sStar (S.varpi P N1 k) (m + 2) *
          rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) (m + 2) ^ b
      ≤ logGain P N1 k (m + 2) ^ (2 * b + 2) * S.sigma m ^ (b + 1) / S.sigma (m + 1) := hterm
    _ ≤ (q3 ^ 12 * (A ^ 2 / a)) ^ b * Real.log (N P N1 m) ^ (10 * b) := hmid0
    _ ≤ (q3 ^ 12 * (A ^ 2 / a)) ^ b * gaugePi P N1 m ^ b := by
        rw [pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hyPi b)
            (by positivity)

/-- The steering sum of order `b ≤ Q_m` from the stages up to `m + 1`, the middle stage `m + 2`
and the decaying tail: it converges and is at most `(u + w + 3)^b Π^b`. -/
private theorem steeringSum_split_le {P : DesignParams} {N1 : ℝ} (hP : P.Admissible)
    {lam X σ : ℕ → ℝ} {m b : ℕ} {u w Pi : ℝ} (hb : 1 ≤ b) (hbQ : b ≤ Q P m)
    (hlam0 : ∀ l, 1 ≤ l → 0 ≤ lam l) (hX0 : ∀ l, 1 ≤ l → 0 ≤ X l)
    (hdecay : ∀ l, 3 ≤ l → ∀ (b : ℕ) (θ : ℝ), 0 ≤ θ → (b : ℝ) + 1 + θ + 1 / 2 ≤
      (Q P (l - 1) : ℝ) →
      lam l * X l ^ b * σ (l - 2) ^ θ ≤ Real.exp (-(Real.log (N P N1 (l - 2)) / 64)))
    (hlogNj : ∀ j, 1 ≤ j → Real.log N1 ≤ Real.log (N P N1 j)) (h32 : 32 ≤ Real.log N1)
    (hnear : (∑ l ∈ Finset.Icc 1 (m + 1), lam l * X l ^ b) ≤ (w + 1) * Pi ^ b)
    (hmid : lam (m + 2) * X (m + 2) ^ b ≤ u ^ b * Pi ^ b) (hPi1 : 1 ≤ Pi) (hu0 : 0 ≤ u)
    (hw : 0 ≤ w) :
    CrossSummable lam X b ∧ crossSum lam X b ≤ (u + (w + 1 + 2)) ^ b * Pi ^ b := by
  set f : ℕ → ℝ := fun l ↦ crossTerm lam X b l with hf_def
  set x : ℕ → ℝ := fun l ↦ Real.log (N P N1 (l - 2)) with hx_def
  have hf0 : ∀ l, 0 ≤ f l := by
    intro l
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp only [hf_def, crossTerm_zero]; exact le_rfl
    · simp only [hf_def, crossTerm_of_one_le _ _ _ h]
      exact mul_nonneg (hlam0 l h) (pow_nonneg (hX0 l h) _)
  have hfx : ∀ l, m + 3 ≤ l → f l ≤ Real.exp (-(x l / 64)) := by
    intro l hl
    simp only [hf_def, hx_def, crossTerm_of_one_le _ _ _ (show 1 ≤ l by omega)]
    have hbQ' : (b : ℝ) + 1 + 0 + 1 / 2 ≤ (Q P (l - 1) : ℝ) := by
      have h2 : b + 2 ≤ Q P (l - 1) := by unfold Q at hbQ ⊢; omega
      have : ((b + 2 : ℕ) : ℝ) ≤ (Q P (l - 1) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
    have h := hdecay l (by omega) b 0 le_rfl hbQ'
    rw [Real.rpow_zero, mul_one] at h
    exact h
  have hgrow : ∀ l, m + 3 ≤ l → x l + 64 ≤ x (l + 1) := by
    intro l hl
    simp only [hx_def]
    rw [show l + 1 - 2 = l - 2 + 1 from by omega,
        lem418a_log_N_succ' P N1 (show 1 ≤ l - 2 by omega)]
    have hQ3r : (3 : ℝ) ≤ (Q P (l - 2 + 1) : ℝ) := by
      have : 3 ≤ Q P (l - 2 + 1) := by unfold Q; have := hP.q0_large; omega
      exact_mod_cast this
    have hx32 : 32 ≤ Real.log (N P N1 (l - 2)) :=
      le_trans h32 (hlogNj (l - 2) (by omega))
    have h3x : 3 * Real.log (N P N1 (l - 2)) ≤
        (Q P (l - 2 + 1) : ℝ) * Real.log (N P N1 (l - 2)) :=
      mul_le_mul_of_nonneg_right hQ3r (by linarith)
    linarith
  have hx0' : 0 ≤ x (m + 3) := by grind
  obtain ⟨hsumT, htail⟩ := summable_tail_of_le_exp_neg (L0 := m + 3) hf0 hfx hgrow
  obtain ⟨hsumAll, hsplit⟩ := tsum_split_of_summable_tail hsumT
  refine ⟨hsumAll, ?_⟩
  change (∑' l, f l) ≤ (u + (w + 1 + 2)) ^ b * Pi ^ b
  have e3 : m + 3 = (m + 2) + 1 := rfl
  rw [hsplit, e3, sum_range_crossTerm, Finset.sum_Icc_succ_top (show 1 ≤ m + 2 by omega)]
  have htail1 : (∑' l, f (l + (m + 2 + 1))) ≤ 2 := by
    refine htail.trans ?_
    have : Real.exp (-(x (m + 2 + 1) / 64)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hPib : 1 ≤ Pi ^ b := one_le_pow₀ hPi1
  calc (∑ l ∈ Finset.Icc 1 (m + 1), lam l * X l ^ b) + lam (m + 1 + 1) * X (m + 1 + 1) ^ b +
        ∑' l, f (l + (m + 2 + 1))
      ≤ (w + 1) * Pi ^ b + u ^ b * Pi ^ b + 2 * Pi ^ b := by linarith
    _ = (u ^ b + (w + 1 + 2)) * Pi ^ b := by ring
    _ ≤ (u + (w + 1 + 2)) ^ b * Pi ^ b :=
        mul_le_mul_of_nonneg_right (pow_add_le_add_pow hu0 (by linarith) hb)
          (pow_nonneg (zero_le_one.trans hPi1) b)

/-- Lemma 4.18 (a) with an explicit constant: there is `1 ≤ C ≤ 2 (q₀ + 3)^12 ζ_hi e^(G_hi - G_lo/2)
+ c_Λ Λ₁ s_* + 3` and a threshold beyond which every readout with the facts of Lemma S has, at every
stage, summable steering sums of order `b ≤ Q_m` bounded by `C^b Π_m^b`, and the tail decay. -/
theorem exists_steeringSum_bound (W : StageWindows) (P : DesignParams) (ε : ℝ) (hW : W.Valid)
    (hP : P.Admissible) :
    ∃ C : ℝ, 1 ≤ C ∧
      C ≤ 2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
        P.cLam * P.Lambda1 * P.sStar + 3 ∧
      ∃ N' : ℝ, ∀ N1 : ℝ, N' ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
      KAdmissible P k → ReadoutFacts W P ε N1 k S → ∀ m : ℕ, 1 ≤ m →
        (∀ b : ℕ, 1 ≤ b → b ≤ Q P m →
          CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
              (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b ∧
            crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
                (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b ≤
                  C ^ b * gaugePi P N1 m ^ b) ∧
        SteeringTailDecay P N1 k S := by
  have hcSig : 0 < W.cSig := by unfold StageWindows.cSig; exact Real.exp_pos _
  have hCSig : 0 < W.CSig := by
    unfold StageWindows.CSig
    exact mul_pos (by linarith [hW.zetaHi_gt]) (Real.exp_pos _)
  have ha : 0 < Real.sqrt W.cSig := Real.sqrt_pos.2 hcSig
  have hA : 0 < Real.sqrt W.CSig := Real.sqrt_pos.2 hCSig
  set a := Real.sqrt W.cSig with ha_def
  set A := Real.sqrt W.CSig with hA_def
  set c : ℝ := 2 ^ 9 * (1 + |Real.log A| + |Real.log a|)
  have hc0 : 0 ≤ c := by positivity
  set q3 : ℝ := (P.q0 : ℝ) + 3 with hq3_def
  have hw1 : 0 ≤ P.cLam * P.Lambda1 * P.sStar :=
    mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le) hP.sStar_pos.le
  set C : ℝ := q3 ^ 12 * (A ^ 2 / a) + (P.cLam * P.Lambda1 * P.sStar + 1 + 2) with hC_def
  have hu0 : 0 ≤ q3 ^ 12 * (A ^ 2 / a) := by positivity
  obtain ⟨Ns, hNs⟩ := ScheduleFactsClosed.proof W hW P hP (1 / 2) (by norm_num) (by norm_num)
  set Y : ℝ := max (Q P 3 : ℝ) ((2 * c * (Q P 2 : ℝ)) ^ 2)
  have hCle : C ≤ 2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
      P.cLam * P.Lambda1 * P.sStar + 3 := by
    have hA2 : A ^ 2 = W.zetaHi * Real.exp W.Ghi := by
      rw [hA_def, Real.sq_sqrt hCSig.le]; rfl
    have ha2 : a = Real.exp (W.Glo / 2) := by
      rw [ha_def]; change Real.sqrt (Real.exp W.Glo) = _; exact (Real.exp_half _).symm
    have hT : q3 ^ 12 * (A ^ 2 / a) =
        ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) := by
      rw [hA2, ha2, hq3_def, Real.exp_sub]; ring
    rw [hC_def, hT]; linarith
  refine ⟨C, by linarith, hCle, max Ns (Real.exp Y), ?_⟩
  intro N1 hN1 k S hk hS m hm
  have hNs1 : Ns ≤ N1 := (le_max_left _ _).trans hN1
  have hexpY : Real.exp Y ≤ N1 := (le_max_right _ _).trans hN1
  have hY1 : Y ≤ Real.log N1 := by
    rw [← Real.log_exp Y]; exact Real.log_le_log (Real.exp_pos Y) hexpY
  have hQ3 : (Q P 3 : ℝ) ≤ Real.log N1 := (le_max_left _ _).trans hY1
  have hQ3' : (203 : ℝ) ≤ (Q P 3 : ℝ) := by
    have := hP.q0_large
    have : 203 ≤ Q P 3 := by unfold Q; omega
    exact_mod_cast this
  have he1 : Real.exp 1 ≤ Real.log N1 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hcQ2 : c * (Q P 2 : ℝ) ≤ Real.log N1 / Real.log (Real.log N1) := by
    have hy1 : 1 < Real.log N1 := by linarith
    have h1 : (2 * c * (Q P 2 : ℝ)) ^ 2 ≤ Real.log N1 := (le_max_right _ _).trans hY1
    have h0 : 0 ≤ 2 * c * (Q P 2 : ℝ) := by positivity
    have h2 : 2 * c * (Q P 2 : ℝ) ≤ Real.sqrt (Real.log N1) := by
      rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt h1
    have h3 := sqrt_div_two_le_div_log hy1
    linarith
  have hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma := hNs N1 hNs1 k hk S.sigma
  have hCL : ∀ M : ℕ, SchedClockLaw W P N1 S.sigma M :=
    TimeRegularity.ClockSumsStatement.clockLaw_of_lemmaSFacts hS
  have htower := tower_log_bounds P N1 hc0 (le_trans (by norm_num) hP.q0_large) hQ3 he1 hcQ2
  set lam := steerWeight P.cLam P.sStar (S.varpi P N1 k)
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  have hX0 : ∀ l, 1 ≤ l → 0 ≤ X l := fun l hl ↦
    (((hSF l (hCL _)).2.2.2.2.2.2.2.2.2.1).2 l hl le_rfl).2.1.le
  have hlam_small : ∀ M l, 2 ≤ l → l ≤ M → 0 < lam l ∧ lam l ≤ 1 / 2 := fun M l hl hlM ↦
    ((hSF M (hCL _)).2.2.2.2.2.2.2.2.2.2.1).2.1 l hl hlM
  have hlam0 : ∀ l, 1 ≤ l → 0 ≤ lam l := by
    intro l hl
    rcases Nat.lt_or_ge l 2 with h | h
    · obtain rfl : l = 1 := by omega
      change 0 ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) 1
      rw [steerWeight_one P N1 k S]; exact hw1
    · exact (hlam_small l l h le_rfl).1.le
  have hS15 : ∀ j, 1 ≤ j → 1 < N P N1 j ∧ 1 ≤ 1 / 2 * Real.log (N P N1 j) ∧
      (j : ℝ) ^ 2 ≤ Real.log (N P N1 j) ∧ (Q P 1 : ℝ) ^ (j - 1) * Real.log N1 ≤
        Real.log (N P N1 j) ∧
      gaugePi P N1 j ≤ N P N1 j ^ ((5 : ℝ) / (Q P j : ℝ)) ∧
      (2 ≤ j → Real.log (N P N1 j) = (Q P j : ℝ) * Real.log (N P N1 (j - 1)) ∧
        Real.log (N P N1 j) ^ 10 ≤ N P N1 (j - 1)) := fun j hj ↦
    (hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj le_rfl
  have hN1lt : ∀ j, 1 ≤ j → 1 < N P N1 j := fun j hj ↦ (hS15 j hj).1
  have hlogNj : ∀ j, 1 ≤ j → Real.log N1 ≤ Real.log (N P N1 j) := by
    intro j hj
    have h := (hS15 j hj).2.2.2.1
    have hQ1 : (1 : ℝ) ≤ (Q P 1 : ℝ) ^ (j - 1) := one_le_pow₀ (by
      have : 1 ≤ Q P 1 := by unfold Q; omega
      exact_mod_cast this)
    have : Real.log N1 ≤ (Q P 1 : ℝ) ^ (j - 1) * Real.log N1 :=
      le_mul_of_one_le_left (by linarith) hQ1
    exact this.trans h
  have hL3 : ∀ l, 2 ≤ l → (Q P l : ℝ) ≤ Real.log (N P N1 (l - 1)) ∧
      logGain P N1 k l ≤ (Q P l : ℝ) ^ 2 * Real.log (N P N1 (l - 1)) := fun l hl ↦
    (((hSF l (hCL _)).2.2.1).2.2 l (by omega) le_rfl).2.2 hl
  have hL0 : ∀ l, 1 ≤ l → 0 < logGain P N1 k l := fun l hl ↦
    (((hSF l (hCL _)).2.2.2.2.1).1 l hl le_rfl).1
  have hS2 : ∀ j, 1 ≤ j → Real.sqrt W.cSig * N P N1 j ^ (beta / 2) ≤ S.sigma j ∧
      S.sigma j ≤ Real.sqrt W.CSig * N P N1 j ^ (beta / 2) := fun j hj ↦
    (((hSF (j + 1) (hCL _)).2.1) j hj le_rfl).2
  have hPi1 : 1 ≤ gaugePi P N1 m := by
    have h8 := (hSF m (hCL _)).2.2.2.2.2.2.2.1
    exact ((h8.2.2.1 hm).2.2.1).trans (h8.2.2.2.1 m hm le_rfl)
  have hsumX : ∀ n, 1 ≤ n → (∑ i ∈ Finset.Icc 1 (m + 1), X i ^ n) ≤ gaugePi P N1 m ^ n :=
    fun n hn ↦ (((hSF (m + 1) (hCL _)).2.2.2.2.2.2.2.1).2.2.2.2.2.2.1 m hm le_rfl).2.2.2 n hn
  have haA : a ≤ A := by
    have h := hS.clock_window (le_refl 1)
    have hb : 0 < N P N1 1 ^ beta := Real.rpow_pos_of_pos (zero_lt_one.trans (hN1lt 1 le_rfl)) _
    have : W.cSig ≤ W.CSig := le_of_mul_le_mul_right (h.1.trans h.2) hb
    exact Real.sqrt_le_sqrt this
  have hsigU : ∀ j, 1 ≤ j → S.sigma j ≤ A * Real.exp (Real.log (N P N1 j) / 16) := by
    intro j hj
    have h := (hS2 j hj).2
    rwa [rpow_half_beta_eq_exp (zero_lt_one.trans (hN1lt j hj))] at h
  have hsigL : ∀ j, 1 ≤ j → a * Real.exp (Real.log (N P N1 j) / 16) ≤ S.sigma j := by
    intro j hj
    have h := (hS2 j hj).1
    rwa [rpow_half_beta_eq_exp (zero_lt_one.trans (hN1lt j hj))] at h
  have hdecay : ∀ l, 3 ≤ l → ∀ (b : ℕ) (θ : ℝ), 0 ≤ θ → (b : ℝ) + 1 + θ + 1 / 2 ≤
      (Q P (l - 1) : ℝ) →
      lam l * X l ^ b * S.sigma (l - 2) ^ θ ≤ Real.exp (-(Real.log (N P N1 (l - 2)) / 64)) := by
    intro l hl b θ hθ hbQ
    have hl2 : 1 ≤ l - 2 := by omega
    obtain ⟨hTi, hTe, hTc⟩ := htower (l - 2) hl2
    have e1 : l - 2 + 2 = l := by omega
    have e2 : l - 2 + 1 = l - 1 := by omega
    rw [e1] at hTi; rw [e2] at hTc
    have hx0 : 0 < Real.log (N P N1 (l - 2)) := Real.log_pos (hN1lt _ hl2)
    have hy : 1 ≤ Real.log (Real.log (N P N1 (l - 2))) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hTe
    have hlogx : 0 < Real.log (Real.log (N P N1 (l - 2))) := by linarith
    have hbig : 2 ^ 9 * (1 + |Real.log A| + |Real.log a|) * (Q P (l - 1) : ℝ) *
        Real.log (Real.log (N P N1 (l - 2))) ≤ Real.log (N P N1 (l - 2)) := by
      have := (le_div_iff₀ hlogx).1 hTc
      linarith
    have hsucc : Real.log (N P N1 (l - 1)) = (Q P (l - 1) : ℝ) * Real.log (N P N1 (l - 2)) := by
      have := lem418a_log_N_succ' P N1 hl2; rwa [e2] at this
    exact steerWeight_mul_rateX_pow_mul_rpow_le_exp_neg P N1 k S hl hx0 hy hTi hbig hsucc
      (hL0 l (by omega)).le (hL3 l (by omega)).2 ha hA (hS.sigma_pos _) (hsigU _ hl2)
      (hsigL (l - 1) (by omega)) (hX0 l (by omega)) hθ hbQ
  refine ⟨?_, ?_⟩
  swap
  · refine ⟨1 / 4, by norm_num, 2, fun l hl n hn ↦ ?_⟩
    have hbQ : (n : ℝ) + 1 + 1 / 4 + 1 / 2 ≤ (Q P (l - 1) : ℝ) := by
      have : ((n + 2 : ℕ) : ℝ) ≤ (Q P (l - 1) : ℝ) := by exact_mod_cast hn
      push_cast at this
      linarith
    have h := hdecay l hl n (1 / 4) (by norm_num) hbQ
    have hs : 0 < S.sigma (l - 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (hS.sigma_pos _) _
    have h1 : lam l * X l ^ n * S.sigma (l - 2) ^ (1 / 4 : ℝ) ≤ 1 :=
      h.trans (Real.exp_le_one_iff.2 (by grind))
    rw [Real.rpow_neg (hS.sigma_pos _).le, inv_eq_one_div, le_div_iff₀ hs]
    exact h1
  · intro b hb hbQ
    have hnear : (∑ l ∈ Finset.Icc 1 (m + 1), lam l * X l ^ b) ≤
        (P.cLam * P.Lambda1 * P.sStar + 1) * gaugePi P N1 m ^ b :=
      sum_Icc_mul_pow_le (lam := lam) (X := X) (steerWeight_one P N1 k S) hw1
        (fun l hl hlM ↦ (hlam_small (m + 1) l hl hlM).2.trans (by norm_num))
        (fun l hl _ ↦ hX0 l hl) (hsumX b hb)
    have hmid : lam (m + 2) * X (m + 2) ^ b ≤ (q3 ^ 12 * (A ^ 2 / a)) ^ b * gaugePi P N1 m ^ b :=
      steeringSum_mid_le hP hS ha haA hq3_def hm hb hbQ hN1lt (hS15 m hm).2.2.1
        (hL3 (m + 2) (by omega)) (hL0 _ (by omega)) (hX0 _ (by omega)) (hsigU m hm)
        (hsigL (m + 1) (by omega))
    exact steeringSum_split_le hP hb hbQ hlam0 hX0 hdecay hlogNj (by linarith) hnear hmid hPi1
      hu0 hw1

end SteeringSumsStatement

open StageAnalysis in
/-- Lemma 4.18 (a): beyond a threshold on `N₁`, the steering sums of order `b ≤ Q_m` converge and
are at most `c_Q^b Π_m^b`, with the tail decay. -/
theorem SteeringSumsStatement.proof : SteeringSumsStatement := by
  intro W A P B ε hW _ hO _hE hP _hC _hB
  obtain ⟨C, hC1, hCle, N', hmain⟩ :=
    TimeRegularity.SteeringSumsStatement.exists_steeringSum_bound W P ε hW hP
  refine ⟨N', fun N1 hN1 k S hStd m hm ↦ ?_⟩
  obtain ⟨hsum, htail⟩ := hmain N1 hN1 k S hStd.kAdmissible hStd.facts m hm
  have hCQ : C ≤ A.cQ := hCle.trans hO.cQ_ge_sum
  refine ⟨fun b hb hbQ ↦ ⟨(hsum b hb hbQ).1, (hsum b hb hbQ).2.trans ?_⟩, htail⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hCQ b)
    (pow_nonneg (TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 m) b)

end AffineCore.TimeRegularity

end
