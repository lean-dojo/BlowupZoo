/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Soundness
public import DeGregorio.Certificates.ProfileFactors.Pairs
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.ProfileFactors.Pairs

/-!
# Integer lower controls for the canonical denominator

The integer lower controls include the full certified slope-error radius.
`factorLowerPairCheck` decides `FactorLowerPanel` with natural-number arithmetic, CEGA checks
all 8000 panels in four ranges, and the decoding lemmas transport these controls to the exact
spline. The main weight-floor module uses their uniform and endpoint bounds.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

noncomputable section

open Set Polynomial

namespace DeGregorio.Profiles.TimeMargin

open GlobalReplay FactorCertificate CAS.Splines

/-- Lower control numerator, including the entire certified slope error. -/
def integerFactorLower (q center : ℤ) (i : ℕ) (k : Fin 4) : ℤ :=
  hermiteFactorNumerator 800 q ((i : ℤ) - center) (valueInteger i) (valueInteger (i + 1))
    (slopeInteger i) (slopeInteger (i + 1)) (-residualBudget) k

/-- Each of the two denominator factors has all its controls at least minus four. -/
def FactorLowerPanel (i : ℕ) : Prop :=
  (∀ k : Fin 4, -4 * (2400 * 5 * (denominator : ℤ)) ≤ integerFactorLower 5 0 i k) ∧
    (∀ k : Fin 4,
      -4 * (2400 * 3 * (denominator : ℤ)) ≤ integerFactorLower 3 8000 i k) ∧
    (i < 3200 → ∀ k : Fin 4,
      -(3 * (i : ℤ) + k.val) * 5 * (denominator : ℤ) ≤ integerFactorLower 5 0 i k) ∧
    (4800 ≤ i → ∀ k : Fin 4,
      -2 * (24000 - 3 * (i : ℤ) - k.val) * (denominator : ℤ) ≤
        integerFactorLower 3 8000 i k)

instance (i : ℕ) : Decidable (FactorLowerPanel i) := by
  unfold FactorLowerPanel
  infer_instance

/-- The lower control `k` of panel `i`, with the error numerator `-residualBudget`. -/
def factorLowerPair (q center i k : ℕ) : ℕ × ℕ :=
  factorPair q center i (pairNeg (pairOfNat residualBudget)) k

/-- For `i < 8000`, `factorLowerPair q center i k.val` has value
`integerFactorLower q center i k`. -/
theorem pairValue_factorLowerPair (q center : ℕ) {i : ℕ} (hi : i < 8000) (k : Fin 4) :
    pairValue (factorLowerPair q center i k.val) = integerFactorLower q center i k := by
  rw [factorLowerPair, pairValue_factorPair q center hi, pairValue_pairNeg, pairValue_pairOfNat]
  rfl

/-- `FactorLowerPanel i` as natural comparisons. -/
def factorLowerPairCheck (i : ℕ) : Bool :=
  natAll 4 (fun k ↦
    pairLe (pairNeg (pairOfNat (4 * (2400 * 5 * denominator)))) (factorLowerPair 5 0 i k)) &&
  natAll 4 (fun k ↦
    pairLe (pairNeg (pairOfNat (4 * (2400 * 3 * denominator)))) (factorLowerPair 3 8000 i k)) &&
  (Nat.ble 3200 i || natAll 4 (fun k ↦
    pairLe (pairNeg (pairOfNat ((3 * i + k) * 5 * denominator))) (factorLowerPair 5 0 i k))) &&
  (Nat.blt i 4800 || natAll 4 (fun k ↦
    pairLe (pairNeg (pairSmul (2 * denominator)
      (pairSub (pairOfNat 24000) (pairOfNat (3 * i + k))))) (factorLowerPair 3 8000 i k)))

private theorem factorLowerPanel_of_pair {i : ℕ} (hi : i < 8000)
    (h : factorLowerPairCheck i = true) :
    FactorLowerPanel i := by
  simp only [factorLowerPairCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun hi' k ↦ ?_, fun hi' k ↦ ?_⟩
  · have hk := (pairLe_iff _ _).mp (natAll_spec h₁ k.isLt)
    have he : pairValue (pairNeg (pairOfNat (4 * (2400 * 5 * denominator)))) =
        -4 * (2400 * 5 * (denominator : ℤ)) := by
      simp only [pairValue_pairNeg, pairValue_pairOfNat]
      push_cast
      ring
    rw [he, pairValue_factorLowerPair 5 0 hi] at hk
    exact hk
  · have hk := (pairLe_iff _ _).mp (natAll_spec h₂ k.isLt)
    have he : pairValue (pairNeg (pairOfNat (4 * (2400 * 3 * denominator)))) =
        -4 * (2400 * 3 * (denominator : ℤ)) := by
      simp only [pairValue_pairNeg, pairValue_pairOfNat]
      push_cast
      ring
    rw [he, pairValue_factorLowerPair 3 8000 hi] at hk
    exact hk
  · have hk := (pairLe_iff _ _).mp (natAll_spec (h₃.resolve_left (by omega)) k.isLt)
    have he : pairValue (pairNeg (pairOfNat ((3 * i + k.val) * 5 * denominator))) =
        -(3 * (i : ℤ) + k.val) * 5 * (denominator : ℤ) := by
      simp only [pairValue_pairNeg, pairValue_pairOfNat]
      push_cast
      ring
    rw [he, pairValue_factorLowerPair 5 0 hi] at hk
    exact hk
  · have hk := (pairLe_iff _ _).mp (natAll_spec (h₄.resolve_left (by omega)) k.isLt)
    have he : pairValue (pairNeg (pairSmul (2 * denominator)
        (pairSub (pairOfNat 24000) (pairOfNat (3 * i + k.val))))) =
        -2 * (24000 - 3 * (i : ℤ) - k.val) * (denominator : ℤ) := by
      simp only [pairValue_pairNeg, pairValue_pairSmul, pairValue_pairSub, pairValue_pairOfNat]
      push_cast
      ring
    rw [he, pairValue_factorLowerPair 3 8000 hi] at hk
    exact hk

private theorem lower_checked_0 : natAll 2000 (fun k ↦ factorLowerPairCheck (0 + k)) = true := by
  cega [fast]

private theorem lower_checked_1 :
    natAll 2000 (fun k ↦ factorLowerPairCheck (2000 + k)) = true := by
  cega [fast]

private theorem lower_checked_2 :
    natAll 2000 (fun k ↦ factorLowerPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem lower_checked_3 :
    natAll 2000 (fun k ↦ factorLowerPairCheck (6000 + k)) = true := by
  cega [fast]

/-- Every canonical panel has the uniform and applicable endpoint lower controls. -/
theorem all_factor_lower_panels (i : Fin 8000) : FactorLowerPanel i.val := by
  apply factorLowerPanel_of_pair i.isLt
  have hi := i.isLt
  rcases (by omega : i.val < 2000 ∨ (2000 ≤ i.val ∧ i.val < 4000) ∨
      (4000 ≤ i.val ∧ i.val < 6000) ∨ 6000 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec lower_checked_0 (by omega) (by omega)
  · exact natAll_range_spec lower_checked_1 h.1 (by omega)
  · exact natAll_range_spec lower_checked_2 h.1 (by omega)
  · exact natAll_range_spec lower_checked_3 h (by omega)

/-- The integer lower control decodes to the candidate control minus its radius. -/
private theorem integerFactorLower_decode (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) :
    factorControl (1 / q) ((center : ℝ) / 800) candidateSlopes i k -
      factorRadius (1 / q) ((center : ℝ) / 800) i k * (GlobalReplay.slopeError) =
      (integerFactorLower q center i.val k : ℝ) / (2400 * q * denominator) := by
  have hs : referenceMesh.panelLeft i - (center : ℝ) / 800 =
      (((i.val : ℤ) - center : ℤ) : ℝ) / 800 := by
    change (i.val : ℝ) / 800 - (center : ℝ) / 800 = _
    push_cast
    cas
  have he : -GlobalReplay.slopeError = (-residualBudget : ℤ) / denominator := by
    simp only [GlobalReplay.slopeError, Int.cast_neg, Int.cast_natCast, neg_div]
  rw [sub_eq_add_neg, ← mul_neg, he]
  simp only [factorControl, factorRadius,
    EndpointReplay.sourceRoundedValues, all_values_eq, hs]
  have h := hermiteFactorControl_add_radius_eq_numerator 800 q (denominator : ℤ)
    ((i.val : ℤ) - center) (valueInteger i.val) (valueInteger (i.val + 1))
    (slopeInteger i.val) (slopeInteger (i.val + 1)) (-residualBudget)
    (by norm_num) hq k
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h
  simpa only [integerFactorLower, certifiedValues, candidateSlopes, realVector, rationalVector,
    Fin.val_castSucc, Fin.val_succ] using h

/-- The exact slopes lie above the decoded lower control, including at all knots. -/
theorem integerFactorLower_le_exact (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) :
    (integerFactorLower q center i.val k : ℝ) / (2400 * q * denominator) ≤
      factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k := by
  rw [← integerFactorLower_decode q center hq i k]
  have hpoint (j : Fin 8001) :
      |exactSlopes j - candidateSlopes j| ≤ GlobalReplay.slopeError := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm (candidateSlopes - exactSlopes) j).trans global_slope_error
  have h := abs_hermiteFactorControl_sub_le (1 / (q : ℝ))
    (referenceMesh.panelLeft i - (center : ℝ) / 800) (1 / 800)
    (EndpointReplay.sourceRoundedValues i.castSucc)
    (EndpointReplay.sourceRoundedValues i.succ)
    (exactSlopes i.castSucc) (exactSlopes i.succ)
    (candidateSlopes i.castSucc) (candidateSlopes i.succ)
    (GlobalReplay.slopeError) k (hpoint _) (hpoint _)
  unfold factorControl factorRadius
  linarith only [(abs_le.mp h).1]

/-- A cleared integer lower bound gives the real lower control. -/
theorem neg_four_le_factorControl_of_integer (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4)
    (h : -4 * (2400 * q * (denominator : ℤ)) ≤ integerFactorLower q center i.val k) :
    -4 ≤ factorControl (1 / q) ((center : ℝ) / 800) exactSlopes i k := by
  apply le_trans _ (integerFactorLower_le_exact q center hq i k)
  have hd : (0 : ℝ) < 2400 * q * denominator :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq)) (by norm_num [denominator])
  apply (le_div_iff₀ hd).mpr
  exact_mod_cast h

end DeGregorio.Profiles.TimeMargin
