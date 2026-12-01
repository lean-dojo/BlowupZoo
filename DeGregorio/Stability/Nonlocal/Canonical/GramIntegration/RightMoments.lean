/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.OriginMoments
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Certificate
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive
public import CAS.CEGA
public meta import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.OriginMoments
public meta import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.Certificate
public meta import DeGregorio.Stability.Nonlocal.Canonical.Curvature.EndpointPrimitive

/-!
# Signed moment bounds on the final paper panel

The distance to ten cancels the pole of the square root of the weight. The
mean correction uses the quadratic profile remainder; the endpoint correction
uses its exact linear dependence on the other five moments. This retains the
small coefficients multiplying the only nonzero limiting velocity moment.
-/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ
local notation "C" => RationalInterval.const

/-- The last complete paper panel. -/
def rightCoordinateBox : RationalInterval := ⟨⟨7999 / 800, 10⟩, by norm_num⟩

/-- Nonnegative distance to the support boundary on that panel. -/
def rightDistanceBox : RationalInterval := ⟨⟨0, 1 / 800⟩, by norm_num⟩

/-- The scaled origin velocity moment stays negative and small. -/
def rightOriginBox : RationalInterval :=
  divPositiveOrZero ((C (-2)).mul rightDistanceBox) (piBox.mul rightCoordinateBox)

/-- The endpoint velocity moment after its simple pole cancels. -/
def rightEndpointBox : RationalInterval :=
  divPositiveOrZero ((C 2).mul rightCoordinateBox)
    (piBox.mul (rightCoordinateBox.add (C 10)))

/-- An explicit logarithmic estimate after multiplication by the endpoint distance. -/
def rightMeanBox : RationalInterval := ⟨⟨0, 1 / 2000⟩, by norm_num⟩

/-- The first corrected moment is regular on the right cutoff plateau. -/
def rightOriginCorrectionBox : RationalInterval :=
  ((divPositiveOrZero rightDistanceBox (rightCoordinateBox.powNat 3)).add
    (divPositiveOrZero ((C (1 / 400)).mul rightDistanceBox) rightCoordinateBox)).neg

/-- The mean correction retains its quadratic zero before multiplication by the weight. -/
def rightMeanCorrectionBox : RationalInterval :=
  ((rightDistanceBox.mul (ReserveCells.Right.scaledWeight 63)).mul
    ⟨⟨-1 / 5, 1 / 5⟩, by norm_num⟩).sub ((C (6 / 3125)).mul rightMeanBox)

/-- Signed enclosures for all six numerators after multiplication by `10-x`. -/
def rightMomentBox (i : Fin 3 × Bool) : RationalInterval :=
  let k := (((C (1 / 500)).mul piBox).sub (C (6 / 3125))).mul rightEndpointBox
  let h3 := (((rightMeanCorrectionBox.sub rightOriginCorrectionBox).sub
    (((C (1 / 800)).mul piBox).mul rightOriginBox)).add k).sub
      ((C (6 / 3125)).mul rightMeanBox)
  if i.2 then
    ![rightOriginCorrectionBox, rightMeanCorrectionBox, h3] i.1
  else ![rightOriginBox, rightMeanBox, rightEndpointBox] i.1

/-- Coordinates on the stated collar match the last checked reserve cell. -/
theorem rightCoordinateBox_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightCoordinateBox.MemReal x ∧ (ReserveCells.Right.coordinate 63).MemReal x := by
  constructor
  · norm_num only [rightCoordinateBox, MemReal, Rat.cast_div, Rat.cast_ofNat]
    exact ⟨hx.1, hx.2.le⟩
  · change (DeGregorio.Certificates.Residual.referencePanelCell
      (ReserveCells.Right.cellIndex 63)).MemReal x
    norm_num [DeGregorio.Certificates.Residual.referencePanelCell,
      DeGregorio.Certificates.Residual.panelLeftQ,
      DeGregorio.Certificates.Residual.panelRightQ,
      ReserveCells.Right.cellIndex, MemReal]
    exact ⟨hx.1, hx.2.le⟩

private theorem right_distance_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightDistanceBox.MemReal (10 - x) := by
  norm_num only [rightDistanceBox, MemReal, Rat.cast_zero, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  constructor <;> linarith [hx.1, hx.2]

private theorem right_origin_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightOriginBox.MemReal ((10 - x) * g0 x) := by
  have h := divPositiveOrZero_sound (by cega [fast] : 0 < (piBox.mul rightCoordinateBox).lo)
    (mul_sound (memReal_const (-2)) (right_distance_sound hx))
    (mul_sound piBox_sound (rightCoordinateBox_sound hx).1)
  change rightOriginBox.MemReal _ at h
  convert h using 1
  norm_num only [Rat.cast_neg, Rat.cast_ofNat]
  unfold g0
  cas

private theorem right_endpoint_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightEndpointBox.MemReal ((10 - x) * gL 10 x) := by
  have h := divPositiveOrZero_sound
    (by cega [fast] : 0 < (piBox.mul (rightCoordinateBox.add (C 10))).lo)
    (mul_sound (memReal_const 2) (rightCoordinateBox_sound hx).1)
    (mul_sound piBox_sound (add_sound (rightCoordinateBox_sound hx).1 (memReal_const 10)))
  change rightEndpointBox.MemReal _ at h
  convert h using 1
  norm_num only [Rat.cast_ofNat]
  unfold gL
  have hpi := Real.pi_ne_zero
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hgap : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by linarith [hx.1]) (sub_pos.mpr hx.2).ne'
  cas

private theorem right_mean_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightMeanBox.MemReal ((10 - x) * gc 10 x) := by
  have hd : 0 < 10 - x := sub_pos.mpr hx.2
  have hp : 0 < 10 + x := by linarith [hx.1]
  have hlog0 : 0 ≤ Real.log ((10 + x) / (10 - x)) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith [hx.1]))
  have log_upper (t : ℝ) (ht : t ∈ Icc (20 : ℝ) 20) :
      Real.log t ≤ 4 := by cega
  have hlog : Real.log (10 + x) ≤ 4 :=
    (Real.log_le_log hp (by linarith [hx.2] : 10 + x ≤ 20)).trans
      (log_upper 20 ⟨le_rfl, le_rfl⟩)
  have ht := Curvature.endpoint_mul_log_mem ⟨hx.1, hx.2.le⟩
  rw [show x - 10 = -(10 - x) by ring, Real.log_neg_eq_log, neg_mul] at ht
  have he : (10 - x) * gc 10 x =
      ((10 - x) * Real.log (10 + x) - (10 - x) * Real.log (10 - x)) /
        (10 * Real.pi) := by
    unfold gc
    rw [Real.log_div hp.ne' hd.ne']
    ring
  norm_num only [rightMeanBox, MemReal, Rat.cast_zero, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  refine ⟨mul_nonneg hd.le (div_nonneg hlog0 (by positivity)), ?_⟩
  rw [he, div_le_iff₀ (by positivity : (0 : ℝ) < 10 * Real.pi)]
  have hm := mul_le_mul_of_nonneg_left hlog hd.le
  nlinarith [ht.2, Real.pi_gt_three, hx.1]

private theorem right_originCorrection_sound {x : ℝ}
    (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightOriginCorrectionBox.MemReal ((10 - x) * g1 (deriv f₀) originCutoff φ x) := by
  have hc := (rightCoordinateBox_sound hx).1
  have hd := right_distance_sound hx
  have h := neg_sound (add_sound
    (divPositiveOrZero_sound (by cega [fast] : 0 < (rightCoordinateBox.powNat 3).lo)
      hd (powNat_sound hc 3))
    (divPositiveOrZero_sound (by norm_num [rightCoordinateBox])
      (mul_sound (memReal_const (1 / 400)) hd) hc))
  change rightOriginCorrectionBox.MemReal _ at h
  convert h using 1
  have hx6 : 6 ≤ x := by linarith [hx.1]
  simp only [g1, originCutoff_eq_zero hx6, mul_zero, zero_mul, sub_zero, g0]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas using Real.pi_ne_zero

private theorem right_meanCorrection_sound {x : ℝ}
    (hx : x ∈ Ico (7999 / 800 : ℝ) 10) :
    rightMeanCorrectionBox.MemReal
      ((10 - x) * g2 10 (deriv f₀) originCutoff rightCutoff φ x) := by
  have hq : (⟨⟨-1 / 5, 1 / 5⟩, by norm_num⟩ : RationalInterval).MemReal
      ((f₀ x - (x - 10) * deriv f₀ x) / (10 - x) ^ 2) := by
    have hb : |(f₀ x - (x - 10) * deriv f₀ x) / (10 - x) ^ 2| ≤ 1 / 5 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (10 - x)),
        div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hx.2))]
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using abs_rightRemainder_le hx
    simpa only [MemReal, Rat.cast_div, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, neg_div] using abs_le.mp hb
  have h := sub_sound
    (mul_sound (mul_sound (right_distance_sound hx)
      (ReserveCells.Right.scaledWeight_mem 63 (rightCoordinateBox_sound hx).2 hx.2)) hq)
    (mul_sound (memReal_const (6 / 3125)) (right_mean_sound hx))
  change rightMeanCorrectionBox.MemReal _ at h
  convert h using 1
  have hx6 : 6 ≤ x := by linarith [hx.1]
  rw [meanCorrectedMoment_eq_remainders ⟨by linarith, hx.2⟩]
  simp only [originCutoff_eq_zero hx6, rightCutoff_eq_one hx6,
    zero_mul, zero_add, one_mul, a3_ten]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  generalize f₀ x = f, deriv f₀ x = d, φ x = w, gc 10 x = c
  cas using (sub_pos.mpr hx.2).ne'

/-- Every signed moment interval holds throughout the explicit last panel. -/
theorem rightMomentBox_sound {x : ℝ} (hx : x ∈ Ico (7999 / 800 : ℝ) 10)
    (i : Fin 3 × Bool) : (rightMomentBox i).MemReal ((10 - x) * n₀ i x) := by
  have h0 := right_origin_sound hx
  have hL := right_endpoint_sound hx
  have hc := right_mean_sound hx
  have h1 := right_originCorrection_sound hx
  have h2 := right_meanCorrection_sound hx
  rcases i with ⟨i, b⟩
  cases b <;> fin_cases i
  · exact h0
  · exact hc
  · exact hL
  · exact h1
  · exact h2
  · change (rightMomentBox (2, true)).MemReal
      ((10 - x) * g3 10 (deriv f₀) rightCutoff φ x)
    have h := sub_sound (add_sound
      (sub_sound (sub_sound h2 h1)
        (mul_sound (mul_sound (memReal_const (1 / 800)) piBox_sound) h0))
      (mul_sound (sub_sound (mul_sound (memReal_const (1 / 500)) piBox_sound)
        (memReal_const (6 / 3125))) hL))
      (mul_sound (memReal_const (6 / 3125)) hc)
    change (rightMomentBox (2, true)).MemReal _ at h
    convert h using 1
    rw [g3_eq_linear_combination (chiOrigin := originCutoff), a3_ten]
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    generalize g2 10 (deriv f₀) originCutoff rightCutoff φ x = a,
      g1 (deriv f₀) originCutoff φ x = b, g0 x = o, gL 10 x = l, gc 10 x = c
    cas

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration
