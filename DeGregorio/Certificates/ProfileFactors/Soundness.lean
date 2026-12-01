/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Integers
public import DeGregorio.Profiles.Reconstruction.Signs
public import DeGregorio.Certificates.SlopeResidual.Global

/-!
# Soundness of the exact integer weight-factor checks

The integer expressions decode to the Bernstein controls enlarged by the
certified slope-error radius. This connects the checked signs to
`FactorControlBounds` for the canonical exact-mesh profile.
-/

@[expose] public section

open CAS.Splines.HermiteSlopeSystem CAS.Numerics

noncomputable section

namespace DeGregorio.Profiles.FactorCertificate

open GlobalReplay CAS.Splines

/-- The candidate upper control is exactly the decoded integer certificate. -/
theorem factorUpper_eq_integer (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) :
    factorUpper (1 / q) ((center : ℝ) / 800) candidateSlopes
        (GlobalReplay.slopeError) i k =
      (integerFactorUpper q center i.val k : ℝ) / (2400 * q * denominator) := by
  have hs : referenceMesh.panelLeft i - (center : ℝ) / 800 =
      (((i.val : ℤ) - center : ℤ) : ℝ) / 800 := by
    change (i.val : ℝ) / 800 - (center : ℝ) / 800 = _
    push_cast
    cas
  simp only [factorUpper, factorControl, factorRadius,
    EndpointReplay.sourceRoundedValues, all_values_eq, hs, GlobalReplay.slopeError]
  have h := hermiteFactorControl_add_radius_eq_numerator 800 q (denominator : ℤ)
    ((i.val : ℤ) - center) (valueInteger i.val) (valueInteger (i.val + 1))
    (slopeInteger i.val) (slopeInteger (i.val + 1)) residualBudget
    (by norm_num) hq k
  norm_num only [Int.cast_ofNat, Int.cast_natCast] at h
  simpa only [integerFactorUpper, certifiedValues, candidateSlopes, realVector, rationalVector,
    Fin.val_castSucc, Fin.val_succ] using h

/-- Nonpositive integer controls imply nonpositive real candidate upper controls. -/
private theorem factorUpper_nonpos_of_integer (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) (h : integerFactorUpper q center i.val k ≤ 0) :
    factorUpper (1 / q) ((center : ℝ) / 800) candidateSlopes
      (GlobalReplay.slopeError) i k ≤ 0 := by
  rw [factorUpper_eq_integer q center hq]
  have hn : (integerFactorUpper q center i.val k : ℝ) ≤ 0 := by exact_mod_cast h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact div_nonpos_of_nonpos_of_nonneg hn
    (mul_nonneg (mul_nonneg (by norm_num) hqr.le) (Nat.cast_nonneg _))

/-- Strict integer controls imply strict real candidate upper controls. -/
private theorem factorUpper_neg_of_integer (q center : ℤ) (hq : 0 < q)
    (i : Fin 8000) (k : Fin 4) (h : integerFactorUpper q center i.val k < 0) :
    factorUpper (1 / q) ((center : ℝ) / 800) candidateSlopes
      (GlobalReplay.slopeError) i k < 0 := by
  rw [factorUpper_eq_integer q center hq]
  have hn : (integerFactorUpper q center i.val k : ℝ) < 0 := by exact_mod_cast h
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  exact div_neg_of_neg_of_pos hn
    (mul_pos (mul_pos (by norm_num) hqr) (by norm_num [denominator]))

/-- A complete finite region certificate discharges every control hypothesis. -/
theorem factorControlBounds_of_integer (q center : ℤ) (hq : 0 < q)
    (first last : ℕ)
    (h : ∀ i : Fin 8000, first ≤ i.val → i.val < last →
      FactorPanelCheck q center first last i.val) :
    FactorControlBounds (1 / q) ((center : ℝ) / 800) first last
      candidateSlopes (GlobalReplay.slopeError) := by
  constructor
  · intro i hi hj k
    exact factorUpper_nonpos_of_integer q center hq i k ((h i hi hj).1 k)
  · intro i hi hj
    exact factorUpper_neg_of_integer q center hq i 0 ((h i hi.le hj).2.1 hi)
  · intro i hi hj
    exact factorUpper_neg_of_integer q center hq i 3 ((h i hi (by omega)).2.2 hj)

end DeGregorio.Profiles.FactorCertificate
