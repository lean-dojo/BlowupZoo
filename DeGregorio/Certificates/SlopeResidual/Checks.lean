/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Data

/-!
# Soundness of per-node numerical certificates

A check decodes the proposed final smoothed word and slope word exactly, excludes
exceptional values, bounds the value numerator, and bounds the normalized integer
slope residual. Agreement with the thirty-sweep computation is a separate
hypothesis; the checker never evaluates the recursive source profile.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange

/-- Checks for one final word and its independently proposed slope. -/
structure NodeCheck (x : Model FloatFormat.binary64) (i : ℕ) : Prop where
  /-- The final value decodes to its proposed common-denominator rational. -/
  value_decoding : Model.toRat? x = some ((valueInteger i : ℚ) / denominator)
  /-- The slope word decodes to its proposed common-denominator rational. -/
  slope_decoding :
    Model.toRat? (candidateFloat i) = some ((slopeInteger i : ℚ) / denominator)
  /-- The final value numerator gives a real value at least `-4`. -/
  value_lower : -(4 * (denominator : ℤ)) ≤ valueInteger i
  /-- The final value numerator is nonpositive, including at the endpoints. -/
  value_nonpos : valueInteger i ≤ 0
  /-- Every interior numerator is strictly negative. -/
  interior_negative : 0 < i ∧ i < 8000 → valueInteger i < 0
  /-- The normalized integer residual lies within this row's budget. -/
  residual_bound :
    |integerResidual valueInteger slopeInteger i| ≤ integerMargin i * residualBudget
  /-- The endpoint-normalized input is finite. -/
  initial_finite : Model.isFinite (SmoothingWindow.normalizedValue i) = true

instance (x : Model FloatFormat.binary64) (i : ℕ) : Decidable (NodeCheck x i) := by
  exact decidable_of_iff
    (Model.toRat? x = some ((valueInteger i : ℚ) / denominator) ∧
      Model.toRat? (candidateFloat i) = some ((slopeInteger i : ℚ) / denominator) ∧
      -(4 * (denominator : ℤ)) ≤ valueInteger i ∧ valueInteger i ≤ 0 ∧
      (0 < i ∧ i < 8000 → valueInteger i < 0) ∧
      |integerResidual valueInteger slopeInteger i| ≤ integerMargin i * residualBudget ∧
      Model.isFinite (SmoothingWindow.normalizedValue i) = true)
    ⟨fun ⟨hv, hs, hlo, hhi, hneg, hr, hf⟩ ↦
      ⟨hv, hs, hlo, hhi, hneg, hr, hf⟩,
      fun h ↦ ⟨h.value_decoding, h.slope_decoding,
        h.value_lower, h.value_nonpos, h.interior_negative, h.residual_bound, h.initial_finite⟩⟩

/-- The recorded stage covers every checked node, and every node passes its numeric checks. -/
def BlockCheck (w : SmoothingWindow) (base count : ℕ) : Prop :=
  ∀ j : Fin count, w.Covers (base + j.val) ∧ NodeCheck (w.value (base + j.val)) (base + j.val)

instance (w : SmoothingWindow) (base count : ℕ) : Decidable (BlockCheck w base count) := by
  unfold BlockCheck SmoothingWindow.Covers
  infer_instance

/-- The checked claims refer to the source-order value, not only to a stored candidate. -/
def CertifiedNode (i : Fin 8001) : Prop := NodeCheck (smoothedProfile 30 i) i.val

/-- Cached stage agreement transports a successful block check to the profile values. -/
theorem blockCheck_sound (w : SmoothingWindow) (base count : ℕ)
    (hw : w.Matches 30) (hc : BlockCheck w base count)
    (i : Fin 8001) (hlo : base ≤ i.val) (hhi : i.val < base + count) : CertifiedNode i := by
  let j : Fin count := ⟨i.val - base, by omega⟩
  have hj : base + j.val = i.val := by dsimp [j]; omega
  have hn := hc j
  rw [hj] at hn
  unfold CertifiedNode
  rw [hw i hn.1]
  exact hn.2

/-- Exact rational decoding proves the final real value, including zeros at the endpoints. -/
theorem CertifiedNode.value_eq {i : Fin 8001} (h : CertifiedNode i) :
    Model.toReal (smoothedProfile 30 i) = certifiedValues i := by
  have hd := Model.Algebraic.toReal_of_toRat?_eq_some h.value_decoding
  simpa only [certifiedValues, realVector, rationalVector, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast] using hd

/-- Every interior final value is strictly negative, hence nonzero in real semantics. -/
theorem CertifiedNode.value_negative {i : Fin 8001} (h : CertifiedNode i)
    (hi : 0 < i.val ∧ i.val < 8000) : Model.toReal (smoothedProfile 30 i) < 0 := by
  rw [h.value_eq]
  have hv : (valueInteger i.val : ℝ) < 0 := by exact_mod_cast h.interior_negative hi
  exact div_neg_of_neg_of_pos hv (by norm_num [denominator])

/-- The certified residual field supplies the shared Hermite checker's row bound. -/
theorem CertifiedNode.residual_bound {i : Fin 8001} (h : CertifiedNode i) :
    |integerResidual valueInteger slopeInteger i.val| ≤ integerMargin i.val * residualBudget :=
  NodeCheck.residual_bound h

end DeGregorio.Profiles.GlobalReplay
