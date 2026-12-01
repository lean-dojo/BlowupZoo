/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileRemainders
public import DeGregorio.Stability.Nonlocal.Canonical.MomentDomains

/-!
# Signed moment bounds on the origin collar

Multiplication by `x²` removes the weight's square-root pole. The corrected
moments are evaluated using the exact weight identity, before taking intervals;
evaluating their two cubic poles separately would lose the cancellation.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ
local notation "C" => RationalInterval.const

/-- A rational enclosure sufficient for the small endpoint tails. -/
def piBox : RationalInterval := ⟨⟨3, 4⟩, by norm_num⟩

/-- The enclosure concerns the real circle constant. -/
theorem piBox_sound : piBox.MemReal Real.pi := by
  exact ⟨by simpa [piBox, MemReal] using Real.pi_gt_three.le,
    by simpa [piBox, MemReal] using Real.pi_lt_four.le⟩

/-- The origin velocity moment has a fixed sign. -/
def originVelocityBox : RationalInterval := ⟨⟨-1 / 75, 0⟩, by norm_num⟩

/-- Both regular velocity moments are small after multiplication by `x²`. -/
def originRegularBox : RationalInterval := ⟨⟨0, 1 / 10 ^ 7⟩, by norm_num⟩

/-- The exact quadratic remainder bound, before multiplication by `x⁴ φ`. -/
def originRemainderBox : RationalInterval := ⟨⟨-1 / 400, 1 / 400⟩, by norm_num⟩

/-- Signed enclosures for all six desingularized numerators on `(0,1/50]`. -/
def originMomentBox (i : Fin 3 × Bool) : RationalInterval :=
  let q := ReserveCells.Origin.scaledWeight.mul originRemainderBox
  if i.2 then
    ![(q.add (((C (1 / 250)).mul piBox).mul originRegularBox)).sub
        (((C (1 / 800)).mul piBox).mul originVelocityBox),
      q.sub ((C (6 / 3125)).mul originRegularBox),
      ((((C (1 / 500)).mul piBox).add (C (6 / 3125))).mul
        originRegularBox).neg.sub ((C (12 / 3125)).mul originRegularBox)] i.1
  else ![originVelocityBox, originRegularBox, originRegularBox] i.1

private theorem origin_velocity_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    originVelocityBox.MemReal (x ^ 2 * g0 x) := by
  have he : x ^ 2 * g0 x = -(2 * x / Real.pi) := by
    unfold g0
    cas using hx.1.ne'
  rw [he]
  norm_num only [originVelocityBox, MemReal, Rat.cast_neg, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero]
  have hb : 2 * x / Real.pi ≤ 1 / 75 :=
    (div_le_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_three, hx.2])
  exact ⟨by linarith,
    neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hx.1.le) Real.pi_pos.le)⟩

private theorem origin_small_kernel_sound {x k : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) (hk : k ∈ Icc 0 (x / 100)) :
    originRegularBox.MemReal (x ^ 2 * k) := by
  have hp := pow_le_pow_left₀ hx.1.le hx.2 3
  norm_num only [originRegularBox, MemReal, Rat.cast_zero, Rat.cast_div,
    Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨mul_nonneg (sq_nonneg _) hk.1, ?_⟩
  calc
    x ^ 2 * k ≤ x ^ 2 * (x / 100) := mul_le_mul_of_nonneg_left hk.2 (sq_nonneg _)
    _ ≤ 1 / 10000000 := by nlinarith

private theorem origin_endpoint_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    originRegularBox.MemReal (x ^ 2 * gL 10 x) := by
  apply origin_small_kernel_sound hx
  have hgap : 99 ≤ (10 : ℝ) ^ 2 - x ^ 2 := by
    have hp := pow_le_pow_left₀ hx.1.le hx.2 2
    nlinarith
  have hden : 0 < Real.pi * ((10 : ℝ) ^ 2 - x ^ 2) :=
    mul_pos Real.pi_pos (lt_of_lt_of_le (by norm_num) hgap)
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hx.1.le) hden.le, ?_⟩
  change 2 * x / (Real.pi * ((10 : ℝ) ^ 2 - x ^ 2)) ≤ x / 100
  apply (div_le_iff₀ hden).mpr
  have hd : 200 ≤ Real.pi * ((10 : ℝ) ^ 2 - x ^ 2) :=
    (by norm_num : (200 : ℝ) ≤ 3 * 99).trans
      (mul_le_mul Real.pi_gt_three.le hgap (by norm_num) Real.pi_pos.le)
  nlinarith [mul_le_mul_of_nonneg_left hd hx.1.le]

private theorem origin_mean_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    originRegularBox.MemReal (x ^ 2 * gc 10 x) := by
  apply origin_small_kernel_sound hx
  have hm : 0 < 10 - x := by linarith [hx.2]
  have hp : 0 < 10 + x := by linarith [hx.1]
  have hlog0 : 0 ≤ Real.log ((10 + x) / (10 - x)) :=
    Real.log_nonneg ((le_div_iff₀ hm).mpr (by linarith [hx.1]))
  have hlog : Real.log ((10 + x) / (10 - x)) ≤ x / 4 := by
    apply (Real.log_le_sub_one_of_pos (div_pos hp hm)).trans
    have he : (10 + x) / (10 - x) - 1 = 2 * x / (10 - x) := by cas using hm.ne'
    rw [he, div_le_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hx.1.le]
  refine ⟨div_nonneg hlog0 (by positivity), ?_⟩
  change Real.log ((10 + x) / (10 - x)) / (10 * Real.pi) ≤ x / 100
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 10 * Real.pi)).mpr
  nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le hx.1.le]

private theorem origin_remainder_sound {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (1 / 50)) :
    originRemainderBox.MemReal ((f₀ x - x * deriv f₀ x) / x ^ 2) := by
  have hb : |(f₀ x - x * deriv f₀ x) / x ^ 2| ≤ 1 / 400 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg x), div_le_iff₀ (sq_pos_of_pos hx.1)]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using abs_originRemainder_le hx
  simpa only [originRemainderBox, MemReal, Rat.cast_neg, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, neg_div] using abs_le.mp hb

/-- All six interval enclosures hold at every point of the fixed origin collar. -/
theorem originMomentBox_sound {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 50))
    (i : Fin 3 × Bool) : (originMomentBox i).MemReal (x ^ 2 * n₀ i x) := by
  have hx10 : x ∈ Ioo 0 10 := ⟨hx.1, by linarith [hx.2]⟩
  have hx4 : x ≤ 4 := by linarith [hx.2]
  have hx50 : x ∈ Ioc (0 : ℝ) (1 / 50) := ⟨hx.1, by linarith [hx.2]⟩
  have h0 := origin_velocity_sound hx
  have hL := origin_endpoint_sound hx
  have hc := origin_mean_sound hx
  have hq := mul_sound (ReserveCells.Origin.scaledWeight_sound hx50)
    (origin_remainder_sound hx)
  rcases i with ⟨i, b⟩
  cases b <;> fin_cases i
  · exact h0
  · exact hc
  · exact hL
  · change (originMomentBox (0, true)).MemReal
      (x ^ 2 * g1 (deriv f₀) originCutoff φ x)
    have h := sub_sound
      (add_sound hq (mul_sound (mul_sound (memReal_const (1 / 250)) piBox_sound) hL))
      (mul_sound (mul_sound (memReal_const (1 / 800)) piBox_sound) h0)
    change (originMomentBox (0, true)).MemReal _ at h
    convert h using 1
    simp only [originCorrectedMoment_eq_remainders hx10, originCutoff_eq_one hx4,
      rightCutoff_eq_zero hx4, one_mul, zero_mul, add_zero]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    generalize f₀ x = f, deriv f₀ x = d, φ x = w, gL 10 x = l, g0 x = o
    cas using hx.1.ne'
  · change (originMomentBox (1, true)).MemReal
      (x ^ 2 * g2 10 (deriv f₀) originCutoff rightCutoff φ x)
    have h := sub_sound hq (mul_sound (memReal_const (6 / 3125)) hc)
    change (originMomentBox (1, true)).MemReal _ at h
    convert h using 1
    simp only [meanCorrectedMoment_eq_remainders hx10, originCutoff_eq_one hx4,
      rightCutoff_eq_zero hx4, one_mul, zero_mul, add_zero, a3_ten]
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    generalize f₀ x = f, deriv f₀ x = d, φ x = w, gc 10 x = c
    cas using hx.1.ne'
  · change (originMomentBox (2, true)).MemReal
      (x ^ 2 * g3 10 (deriv f₀) rightCutoff φ x)
    have h := sub_sound
      (neg_sound (mul_sound
        (add_sound (mul_sound (memReal_const (1 / 500)) piBox_sound)
          (memReal_const (6 / 3125))) hL))
      (mul_sound (memReal_const (12 / 3125)) hc)
    change (originMomentBox (2, true)).MemReal _ at h
    convert h using 1
    simp only [g3, rightCutoff_eq_zero hx4, mul_zero, zero_mul,
      zero_sub, a3_ten]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    generalize gL 10 x = l, gc 10 x = c
    cas

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
