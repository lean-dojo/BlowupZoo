/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Replay
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Replay

/-!
# Coefficient checks on the adaptive boxes

`BoxCoefficientCheck j` evaluates the four denominator signs and the coefficient budget by
rational interval arithmetic on box `j`. CEGA checks the first 90 boxes here, in ranges of
15 boxes; two further modules check the remaining boxes.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant

open CAS.Numerics CAS.Continuum RationalInterval

/-- The closed rational interval of a group of paper panels. -/
def boxRange (b : CoefficientBox) : RationalInterval :=
  (const ((b.first : ℚ) / 800)).hull (const ((b.last : ℚ) / 800))

/-- The four denominator signs and the scalar budget for an entire grouped box. -/
def BoxCoefficientCheckWith (parameters : MomentParameters) (j : ℕ) : Prop :=
  let b := coefficientBox j
  let X := boxRange b
  let P := profileRange b.bounds
  let S := denominatorRange b.bounds
  (∀ k : Fin 4, 0 < ((coefficientTermsWith parameters X P S) k).2.lo) ∧
    (coefficientRangeWith parameters X P S).hi ≤ parameters.budget

instance (parameters : MomentParameters) (j : ℕ) :
    Decidable (BoxCoefficientCheckWith parameters j) := by
  unfold BoxCoefficientCheckWith
  infer_instance

/-- The four denominator signs and budget for the canonical parameter choice. -/
def BoxCoefficientCheck (j : ℕ) : Prop :=
  BoxCoefficientCheckWith canonicalMomentParameters j

instance (j : ℕ) : Decidable (BoxCoefficientCheck j) := by
  unfold BoxCoefficientCheck
  infer_instance

/-- The decision of `BoxCoefficientCheck j`. -/
def boxCoefficientBoolCheck (j : ℕ) : Bool := decide (BoxCoefficientCheck j)

private theorem box_coefficients_checked_0 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (0 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_15 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (15 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_30 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (30 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_45 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (45 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_60 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (60 + k)) = true := by
  cega [fast]

private theorem box_coefficients_checked_75 :
    natAll 15 (fun k ↦ boxCoefficientBoolCheck (75 + k)) = true := by
  cega [fast]

/-- The first 90 boxes pass their coefficient check. -/
theorem boxCoefficientBoolCheck_of_lt_90 {j : ℕ} (hhi : j < 90) :
    boxCoefficientBoolCheck j = true := by
  rcases (by omega : j < 15 ∨ (15 ≤ j ∧ j < 30) ∨ (30 ≤ j ∧ j < 45) ∨ (45 ≤ j ∧ j < 60) ∨
      (60 ≤ j ∧ j < 75) ∨ 75 ≤ j) with h | h | h | h | h | h
  · exact natAll_range_spec box_coefficients_checked_0 (by omega) (by omega)
  · exact natAll_range_spec box_coefficients_checked_15 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_30 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_45 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_60 h.1 (by omega)
  · exact natAll_range_spec box_coefficients_checked_75 h (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant
