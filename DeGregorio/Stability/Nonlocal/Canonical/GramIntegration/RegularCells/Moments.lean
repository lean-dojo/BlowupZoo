/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Evaluation
public import CAS.Continuum.Interval.Elementary.Log
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Weight
public import DeGregorio.Stability.Nonlocal.Canonical.MomentDomains

/-!
# Signed boundary-moment enclosures and continuum soundness

The six signed interval ranges retain the cancellations in the corrected
profile remainders. Their soundness proofs transfer those ranges to the
canonical exact-slope profile throughout each closed panel.
-/

/-! ## Interval ranges -/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "C" => RationalInterval.const

/-- A total positive logarithm evaluator; soundness requires the positive branch. -/
def positiveLog (I : RationalInterval) : RationalInterval :=
  if h : 0 < I.lo then compact (logRange I h) else C 0

/-- The logarithm range includes its analytic remainder and outward rounding. -/
private theorem positiveLog_sound {I : RationalInterval} {x : ℝ}
    (hI : 0 < I.lo) (hx : I.MemReal x) : (positiveLog I).MemReal (Real.log x) := by
  simpa only [positiveLog, dite_eq_left hI] using compact_sound (logRange_sound I hI hx)

/-- The argument of the mean moment's logarithm. -/
def meanRatio (i : Fin 8000) : RationalInterval :=
  divPositiveOrZero ((C 10).add (inputs i).x) ((C 10).sub (inputs i).x)

/-- The origin velocity moment. -/
def originMoment (i : Fin 8000) : RationalInterval :=
  compact (divPositiveOrZero (C (-2)) (piInterval.mul (inputs i).x))

/-- The logarithmic mean velocity moment. -/
def meanMoment (i : Fin 8000) : RationalInterval :=
  compact (divPositiveOrZero (positiveLog (meanRatio i)) ((C 10).mul piInterval))

/-- The endpoint velocity moment. -/
def endpointMoment (i : Fin 8000) : RationalInterval :=
  compact (divPositiveOrZero ((C 2).mul (inputs i).x) (piInterval.mul (inputs i).gap))

/-- The corrected origin moment, with the cubic-pole cancellation performed first. -/
def correctedOriginMoment (i : Fin 8000) : RationalInterval :=
  let χ := Cutoff.panelRange i.val
  compact (((((χ.mul (ProfileCells.originCell i)).add
    (((C 1).sub χ).mul (ProfileCells.rightThirdCell i))).mul (weight i)).add
      (((C (1 / 250)).mul piInterval).mul (endpointMoment i))).sub
        (((C (1 / 800)).mul piInterval).mul (originMoment i)))

/-- The corrected mean moment uses both full endpoint remainders. -/
def correctedMeanMoment (i : Fin 8000) : RationalInterval :=
  let χ := Cutoff.panelRange i.val
  compact ((((χ.mul (ProfileCells.originCell i)).add
    (((C 1).sub χ).mul (ProfileCells.rightCell i))).mul (weight i)).sub
      ((C (6 / 3125)).mul (meanMoment i)))

/-- The last corrected moment keeps the signed right transport term. -/
def correctedEndpointMoment (i : Fin 8000) : RationalInterval :=
  let s := inputs i
  let χ₁ := (C 1).sub (Cutoff.panelRange i.val)
  compact ((((((C (-2 / 3)).mul (s.x.sub (C 10))).mul s.p).mul χ₁).mul (weight i)).sub
    ((((C (1 / 500)).mul piInterval).add (C (6 / 3125))).mul (endpointMoment i))
    |>.sub ((C (12 / 3125)).mul (meanMoment i)))

/-- The paper's indexing convention: each uncorrected moment is paired with its correction. -/
def momentRange (i : Fin 8000) (j : Fin 3 × Bool) : RationalInterval :=
  if j.2 then
    ![correctedOriginMoment i, correctedMeanMoment i, correctedEndpointMoment i] j.1
  else ![originMoment i, meanMoment i, endpointMoment i] j.1

/-- Positive denominators needed by the three uncorrected moments. -/
def MomentsValid (i : Fin 8000) : Prop :=
  0 < (piInterval.mul (inputs i).x).lo ∧
  0 < ((C 10).sub (inputs i).x).lo ∧
  0 < (meanRatio i).lo ∧
  0 < ((C 10).mul piInterval).lo ∧
  0 < (piInterval.mul (inputs i).gap).lo

instance (i : Fin 8000) : Decidable (MomentsValid i) := by
  unfold MomentsValid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end

/-! ## Whole-panel soundness -/

@[expose] public section

noncomputable section

open Set CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open _root_.DeGregorio.LinearStability VelocityMoments

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "f₀" => interpolatedProfile exactSlopes
local notation "φ" => energyWeight 10 (1 / 200) (1 / 250)
  originCutoff rightCutoff f₀ (deriv f₀)

/-- The rational ratio encloses the logarithm's positive argument. -/
private theorem meanRatio_mem {i : Fin 8000} (hv : MomentsValid i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (meanRatio i).MemReal ((10 + x) / (10 - x)) := by
  have h := divPositiveOrZero_sound hv.2.1 (add_sound (memReal_const 10) hx)
    (sub_sound (memReal_const 10) hx)
  simpa only [meanRatio, inputs, Rat.cast_ofNat] using h

/-- The origin moment is enclosed with its negative sign. -/
theorem originMoment_mem {i : Fin 8000} (hv : MomentsValid i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (originMoment i).MemReal (g0 x) := by
  have h := compact_sound (divPositiveOrZero_sound hv.1 (memReal_const (-2))
    (mul_sound piInterval_sound hx))
  simpa only [originMoment, inputs, g0, Rat.cast_neg, Rat.cast_ofNat] using h

/-- The mean moment includes the certified logarithmic approximation error. -/
theorem meanMoment_mem {i : Fin 8000} (hv : MomentsValid i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (meanMoment i).MemReal (gc 10 x) := by
  have h := compact_sound (divPositiveOrZero_sound hv.2.2.2.1
    (positiveLog_sound hv.2.2.1 (meanRatio_mem hv hx))
    (mul_sound (memReal_const 10) piInterval_sound))
  simpa only [meanMoment, gc, Rat.cast_ofNat] using h

/-- The endpoint moment retains its positive pole until density normalization. -/
private theorem endpointMoment_mem {i : Fin 8000} (hv : MomentsValid i) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) : (endpointMoment i).MemReal (gL 10 x) := by
  have h := compact_sound (divPositiveOrZero_sound hv.2.2.2.2
    (mul_sound (memReal_const 2) hx) (mul_sound piInterval_sound (gap_sound hx)))
  simpa only [endpointMoment, inputs, gL, Rat.cast_ofNat,
    show (10 : ℝ) ^ 2 = 100 by norm_num] using h

/-- The first corrected moment uses the canonical cubic-pole cancellation. -/
private theorem correctedOriginMoment_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) (hm : MomentsValid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (correctedOriginMoment i).MemReal (g1 (deriv f₀) originCutoff φ x) := by
  have hs := mem_support hlo hhi hx
  have hp := mem_panel hx
  have hχ := cutoff_mem hx
  have h := compact_sound (sub_sound (add_sound
    (mul_sound (add_sound
      (mul_sound hχ (ProfileCells.originCell_sound i hs hp))
      (mul_sound (sub_sound (memReal_const 1) hχ)
        (ProfileCells.rightThirdCell_sound i hs hp))) (weight_mem hlo hhi hv hx))
    (mul_sound (mul_sound (memReal_const (1 / 250)) piInterval_sound)
      (endpointMoment_mem hm hx)))
    (mul_sound (mul_sound (memReal_const (1 / 800)) piInterval_sound)
      (originMoment_mem hm hx)))
  change (correctedOriginMoment i).MemReal _ at h
  convert h using 1
  rw [originCorrectedMoment_eq_remainders hs]
  unfold rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- Both full remainders are used before evaluating the corrected mean moment. -/
private theorem correctedMeanMoment_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) (hm : MomentsValid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (correctedMeanMoment i).MemReal (g2 10 (deriv f₀) originCutoff rightCutoff φ x) := by
  have hs := mem_support hlo hhi hx
  have hp := mem_panel hx
  have hχ := cutoff_mem hx
  have h := compact_sound (sub_sound
    (mul_sound (add_sound
      (mul_sound hχ (ProfileCells.originCell_sound i hs hp))
      (mul_sound (sub_sound (memReal_const 1) hχ)
        (ProfileCells.rightCell_sound i hs hp))) (weight_mem hlo hhi hv hx))
    (mul_sound (memReal_const (6 / 3125)) (meanMoment_mem hm hx)))
  change (correctedMeanMoment i).MemReal _ at h
  convert h using 1
  rw [meanCorrectedMoment_eq_remainders hs, a3_ten]
  unfold rightCutoff
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- The last correction is evaluated directly with its signed transport term. -/
private theorem correctedEndpointMoment_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) (hm : MomentsValid i) {x : ℝ} (hx : (referencePanelCell i).MemReal x) :
    (correctedEndpointMoment i).MemReal (g3 10 (deriv f₀) rightCutoff φ x) := by
  obtain ⟨hX, _, hP, _⟩ := inputs_mem hlo hhi hx
  have hχ := sub_sound (memReal_const 1) (cutoff_mem hx)
  have h := compact_sound (sub_sound (sub_sound
    (mul_sound (mul_sound (mul_sound
      (mul_sound (memReal_const (-2 / 3)) (sub_sound hX (memReal_const 10))) hP) hχ)
      (weight_mem hlo hhi hv hx))
    (mul_sound (add_sound (mul_sound (memReal_const (1 / 500)) piInterval_sound)
      (memReal_const (6 / 3125))) (endpointMoment_mem hm hx)))
    (mul_sound (memReal_const (12 / 3125)) (meanMoment_mem hm hx)))
  change (correctedEndpointMoment i).MemReal _ at h
  convert h using 1
  unfold g3 rightCutoff
  rw [a3_ten]
  norm_num only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  cas

/-- All six signed moment intervals enclose the paper numerators. -/
theorem momentRange_mem {i : Fin 8000} (hlo : 0 < i.val) (hhi : i.val < 7999)
    (hv : Valid i) (hm : MomentsValid i) (j : Fin 3 × Bool) {x : ℝ}
    (hx : (referencePanelCell i).MemReal x) :
    (momentRange i j).MemReal
      (numerators 10 (deriv f₀) originCutoff rightCutoff φ j x) := by
  rcases j with ⟨j, b⟩
  cases b <;> fin_cases j <;>
    simp only [momentRange, numerators, Bool.false_eq_true, ↓reduceIte]
  · exact originMoment_mem hm hx
  · exact meanMoment_mem hm hx
  · exact endpointMoment_mem hm hx
  · exact correctedOriginMoment_mem hlo hhi hv hm hx
  · exact correctedMeanMoment_mem hlo hhi hv hm hx
  · exact correctedEndpointMoment_mem hlo hhi hv hm hx

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

end
end
