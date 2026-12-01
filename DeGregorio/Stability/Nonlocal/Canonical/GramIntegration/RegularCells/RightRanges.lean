/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Moments
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRefinement

/-!
# Normalized right-collar moment ranges and their continuum soundness

Multiplication by the positive endpoint distance removes each numerator's
endpoint pole. The denominator is then the reserve times the regularized
energy weight. The exact cancellations and positive interval divisions enclose
every normalized moment and the denominator on the closed collar cells.
-/

/-! ## Normalized interval ranges -/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "C" => RationalInterval.const

/-- The normalized endpoint-velocity moment after cancelling its pole. -/
def rightEndpointMoment (j : Fin 64) : RationalInterval :=
  compact (divPositiveOrZero ((C 2).mul (Right.coordinate j))
    (piInterval.mul ((Right.coordinate j).add (C 10))))

/-- Multiplication by endpoint distance regularizes the origin velocity moment. -/
def rightOriginMoment (j : Fin 64) : RationalInterval :=
  compact ((Right.positiveDistance j).mul (originMoment (Right.cellIndex j)))

/-- The mean moment after multiplication by the positive endpoint distance. -/
def rightMeanMoment (j : Fin 64) : RationalInterval :=
  compact ((Right.positiveDistance j).mul (meanMoment (Right.cellIndex j)))

/-- The first correction is regular on the right cutoff plateau. -/
def rightCorrectedOriginMoment (j : Fin 64) : RationalInterval :=
  compact (((divPositiveOrZero (Right.positiveDistance j) ((Right.coordinate j).powNat 3)).add
    (divPositiveOrZero ((C (1 / 400)).mul (Right.positiveDistance j)) (Right.coordinate j))).neg)

/-- The full right remainder is divided only after its polynomial cancellation. -/
def rightCorrectedMeanMoment (j : Fin 64) : RationalInterval :=
  compact (((divPositiveOrZero (ProfileCells.rightCell (Right.cellIndex j))
    (Right.positiveDistance j)).mul (Refinement.scaledWeight j)).sub
      ((C (6 / 3125)).mul (rightMeanMoment j)))

/-- The exact linear moment relation avoids subtraction of two large profile terms. -/
def rightCorrectedEndpointMoment (j : Fin 64) : RationalInterval :=
  compact (((((rightCorrectedMeanMoment j).sub (rightCorrectedOriginMoment j)).sub
    (((C (1 / 800)).mul piInterval).mul (rightOriginMoment j))).add
      ((((C (1 / 500)).mul piInterval).sub (C (6 / 3125))).mul
        (rightEndpointMoment j))).sub ((C (6 / 3125)).mul (rightMeanMoment j)))

/-- Six signed ranges after cancelling the common endpoint pole. -/
def rightMomentRange (j : Fin 64) (k : Fin 3 × Bool) : RationalInterval :=
  if k.2 then
    ![rightCorrectedOriginMoment j, rightCorrectedMeanMoment j,
      rightCorrectedEndpointMoment j] k.1
  else ![rightOriginMoment j, rightMeanMoment j, rightEndpointMoment j] k.1

/-- The finite normalized denominator on the right collar. -/
def rightDensityWeight (j : Fin 64) : RationalInterval :=
  compact ((Refinement.reserve j).mul (Refinement.scaledWeight j))

/-- The additional denominator checks for normalized collar moments. -/
def RightValid (j : Fin 64) : Prop :=
  MomentsValid (Right.cellIndex j) ∧
  0 < (piInterval.mul ((Right.coordinate j).add (C 10))).lo ∧
  0 < ((Right.coordinate j).powNat 3).lo ∧
  0 < (Right.coordinate j).lo ∧
  0 < (Right.positiveDistance j).lo ∧
  0 < (rightDensityWeight j).lo ∧ Refinement.Valid j

instance (j : Fin 64) : Decidable (RightValid j) := by
  unfold RightValid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end

/-! ## Continuum soundness -/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "c₀" => -u₀ 10 / 10
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)
local notation "R₀" => interactionReserve 10 c₀ c₀ u₀ (deriv u₀) (deriv f₀)
  originCutoff rightCutoff φ (deriv φ)
local notation "n₀" => numerators 10 (deriv f₀) originCutoff rightCutoff φ

/-- The normalized origin moment has no singular factor left. -/
private theorem rightOriginMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) :
    (rightOriginMoment j).MemReal ((10 - x) * g0 x) :=
  compact_sound (mul_sound (Right.positiveDistance_mem j hx) (originMoment_mem hv.1 hx))

/-- The logarithm is evaluated on a finite closed cell before normalization. -/
private theorem rightMeanMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) :
    (rightMeanMoment j).MemReal ((10 - x) * gc 10 x) :=
  compact_sound (mul_sound (Right.positiveDistance_mem j hx) (meanMoment_mem hv.1 hx))

/-- The simple endpoint pole cancels in the normalized velocity moment. -/
private theorem rightEndpointMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightEndpointMoment j).MemReal ((10 - x) * gL 10 x) := by
  have h := compact_sound (divPositiveOrZero_sound hv.2.1 (mul_sound (memReal_const 2) hx)
    (mul_sound piInterval_sound (add_sound hx (memReal_const 10))))
  change (rightEndpointMoment j).MemReal _ at h
  convert h using 1
  norm_num only [Rat.cast_ofNat]
  unfold gL
  have hr := Right.cell_mem_right j hx hx10
  have hpi := Real.pi_ne_zero
  have hp : x + 10 ≠ 0 := by linarith [hr.1]
  have hgap : (10 : ℝ) ^ 2 - x ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (by linarith [hr.1]) (sub_pos.mpr hx10).ne'
  cas

/-- On the right plateau the first correction is an elementary regular expression. -/
private theorem rightCorrectedOriginMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightCorrectedOriginMoment j).MemReal ((10 - x) * g1 (deriv f₀) originCutoff φ x) := by
  have hd := Right.positiveDistance_mem j hx
  have h := compact_sound (neg_sound (add_sound
    (divPositiveOrZero_sound hv.2.2.1 hd (powNat_sound hx 3))
    (divPositiveOrZero_sound hv.2.2.2.1 (mul_sound (memReal_const (1 / 400)) hd) hx)))
  change (rightCorrectedOriginMoment j).MemReal _ at h
  convert h using 1
  simp only [g1, originCutoff_eq_zero (Right.cell_mem_right j hx hx10).1,
    mul_zero, zero_mul, sub_zero, g0]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas using Real.pi_ne_zero

/-- The cancelled Hermite remainder controls the normalized mean correction. -/
private theorem rightCorrectedMeanMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightCorrectedMeanMoment j).MemReal
      ((10 - x) * g2 10 (deriv f₀) originCutoff rightCutoff φ x) := by
  have hr := Right.cell_mem_right j hx hx10
  have hs : x ∈ Ioo (0 : ℝ) 10 := ⟨by linarith [hr.1], hx10⟩
  have h := compact_sound (sub_sound (mul_sound
    (divPositiveOrZero_sound hv.2.2.2.2.1
      (ProfileCells.rightCell_sound (Right.cellIndex j) hs (mem_panel hx))
      (Right.positiveDistance_mem j hx))
      (Refinement.scaledWeight_mem hv.2.2.2.2.2.2 hx hx10))
    (mul_sound (memReal_const (6 / 3125)) (rightMeanMoment_mem hv hx)))
  change (rightCorrectedMeanMoment j).MemReal _ at h
  convert h using 1
  rw [meanCorrectedMoment_eq_remainders hs]
  simp only [originCutoff_eq_zero hr.1, rightCutoff_eq_one hr.1,
    zero_mul, zero_add, one_mul, a3_ten]
  norm_num only [Rat.cast_div, Rat.cast_ofNat]
  generalize f₀ x = f, deriv f₀ x = d, φ x = w, gc 10 x = c
  cas using (sub_pos.mpr hx10).ne'

/-- The exact linear moment relation stays valid after multiplying by the endpoint distance. -/
private theorem rightCorrectedEndpointMoment_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightCorrectedEndpointMoment j).MemReal
      ((10 - x) * g3 10 (deriv f₀) rightCutoff φ x) := by
  have h := compact_sound (sub_sound (add_sound (sub_sound
    (sub_sound (rightCorrectedMeanMoment_mem hv hx hx10)
      (rightCorrectedOriginMoment_mem hv hx hx10))
    (mul_sound (mul_sound (memReal_const (1 / 800)) piInterval_sound)
      (rightOriginMoment_mem hv hx)))
    (mul_sound (sub_sound (mul_sound (memReal_const (1 / 500)) piInterval_sound)
      (memReal_const (6 / 3125))) (rightEndpointMoment_mem hv hx hx10)))
    (mul_sound (memReal_const (6 / 3125)) (rightMeanMoment_mem hv hx)))
  change (rightCorrectedEndpointMoment j).MemReal _ at h
  convert h using 1
  rw [g3_eq_linear_combination (chiOrigin := originCutoff), a3_ten]
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- Every normalized right-collar moment encloses the numerator on the closed cell. -/
theorem rightMomentRange_mem {j : Fin 64} (hv : RightValid j) (k : Fin 3 × Bool)
    {x : ℝ} (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightMomentRange j k).MemReal ((10 - x) * n₀ k x) := by
  rcases k with ⟨k, b⟩
  cases b <;> fin_cases k <;>
    simp only [rightMomentRange, numerators, Bool.false_eq_true, ↓reduceIte]
  · exact rightOriginMoment_mem hv hx
  · exact rightMeanMoment_mem hv hx
  · exact rightEndpointMoment_mem hv hx hx10
  · exact rightCorrectedOriginMoment_mem hv hx hx10
  · exact rightCorrectedMeanMoment_mem hv hx hx10
  · exact rightCorrectedEndpointMoment_mem hv hx hx10

/-- The normalized density weight encloses `R (10-x)^2 φ`. -/
theorem rightDensityWeight_mem {j : Fin 64} (hv : RightValid j) {x : ℝ}
    (hx : (Right.coordinate j).MemReal x) (hx10 : x < 10) :
    (rightDensityWeight j).MemReal (R₀ x * ((10 - x) ^ 2 * φ x)) :=
  compact_sound (mul_sound (Refinement.reserve_mem hv.2.2.2.2.2.2 hx hx10)
    (Refinement.scaledWeight_mem hv.2.2.2.2.2.2 hx hx10))

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end
end
