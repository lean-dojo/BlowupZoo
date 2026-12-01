/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ValuesBalls
public import DeGregorio.Certificates.Residual.Panels.ThirdDerivative
public meta import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ValuesBalls
public import CAS.Numerics.Tactic

/-!
# A checked range for the third source at every midpoint

The existing signed convolution and moment-error enclosure give this range.
The source coefficient tree is used only to enumerate the target indices; no
new numerical table is needed. The range is decided from the balls of the
source sums at precision `192` (`sourceRangeBallCheck`).
-/

@[expose] public section

open CAS.Numerics

open DeGregorio.Profiles
open CAS.Continuum RationalInterval
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

namespace DeGregorio.Certificates.Residual.Convolution.ThirdSource

/-- The reflected source sum, including its certified moment errors, lies in `[-2,2]`. -/
def sourceRangeCheck (i _value : ℕ) : Bool :=
  if h : i < 8000 then
    decide (((sourceSumInterval false ⟨i, h⟩).add
      (sourceSumInterval true ⟨i, h⟩)).absMax ≤ 2)
  else true

private theorem sourceRangeCheck_of_ball {P i : ℕ} (value : ℕ)
    (h : sourceRangeBallCheck P i = true) :
    sourceRangeCheck i value = true := by
  unfold sourceRangeCheck
  split_ifs with hi
  · simp only [sourceRangeBallCheck, sourceRangeBallCheckOf,
      show Nat.blt i 8000 = true from Nat.blt_eq.mpr hi,
      Bool.not_true, Bool.false_or] at h
    have h2 := GridBall.ofNat_encloses P 2
    simp only [Nat.cast_ofNat] at h2
    exact decide_eq_true (GridBall.le_of_leCertain (IntervalBalls.absMax_encloses
      (IntervalBalls.add_encloses (sourceSumBalls_encloses P false ⟨i, hi⟩)
        (sourceSumBalls_encloses P true ⟨i, hi⟩))) h2 h)
  · rfl

private theorem range_checked_0 :
    natAll 32 (fun b ↦ natAll 128 (fun k ↦ fastSourceRangeCheck 192 (0 + b) k)) = true := by
  cega [fast]

private theorem range_checked_1 :
    natAll 32 (fun b ↦ natAll 128 (fun k ↦ fastSourceRangeCheck 192 (32 + b) k)) = true := by
  cega [fast]

/-- Every active midpoint passed the third-source range check. -/
private theorem source_range_checked : (Source.data 3).check sourceRangeCheck 0 = true := by
  apply CoefficientTree.check_of_forall sourceRangeCheck (Source.data 3) 0
  intro i
  apply sourceRangeCheck_of_ball (P := 192)
  have hi : i.val < 8192 := i.isLt
  rw [Nat.zero_add]
  have hf : fastSourceRangeCheck 192 (i.val / 128) (i.val % 128) = true := by
    rcases (by omega : i.val < 4096 ∨ (4096 ≤ i.val ∧ i.val < 8192)) with h | h
    · exact natAll_blocks_spec range_checked_0 (Nat.zero_le _) h
    · exact natAll_blocks_spec range_checked_1 h.1 h.2
  have h := sourceRangeBallCheck_of_fast (Nat.mod_lt _ (by norm_num)) (by omega) hf
  rwa [Nat.div_add_mod] at h

/-- The source part of the third velocity derivative is bounded at all 8000 midpoints. -/
theorem abs_thirdSource_midpoint_le (i : Fin 8000) :
    |velocityThirdSource GlobalReplay.candidateSlopes (referenceMidpointQ i)| ≤ (2 : ℝ) := by
  have hc := (Source.data 3).check_sound sourceRangeCheck 0 source_range_checked
    (show i.val < 2 ^ 13 by omega)
  have hq : ((sourceSumInterval false i).add (sourceSumInterval true i)).absMax ≤ 2 := by
    simpa only [Nat.zero_add, sourceRangeCheck, dite_eq_left i.isLt, decide_eq_true_eq] using hc
  have hs := add_sound (sourceSumInterval_sound false i) (sourceSumInterval_sound true i)
  simp only [Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply',
    Function.iterate_zero_apply, ← Finset.sum_add_distrib] at hs
  have h := (abs_le_absMax hs).trans ((Rat.cast_le (K := ℝ)).mpr hq)
  simpa only [velocityThirdSource, Rat.cast_ofNat] using h

end DeGregorio.Certificates.Residual.Convolution.ThirdSource
