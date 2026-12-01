/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.SourcePairs
public import CAS.Numerics.IntervalBalls

/-!
# Balls for the corrected profile cells

For a center `a = aN / 1600` and a factor `k = kn / kd` the corrected coefficients of panel `i`
are fractions with the common denominator `1600 kd D`, `D` the source denominator, whose
numerators are pair expressions in the source numerators (`correctedCoefficients_eq`).
`correctedCellBalls P i aN kn kd` evaluates `correctedCell` on balls of these fractions with
the same Horner scheme (`correctedCellBalls_encloses`), giving balls of `originCell`,
`rightCell` and `rightThirdCell`.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells

open CAS.Numerics CAS.Continuum RationalInterval
open DeGregorio.Profiles DeGregorio.Certificates.Residual
open DeGregorio.Stability.Nonlocal.Canonical.Convolution (pairFracBall pairFracBall_encloses)

/-- The numerator of coefficient `r` of `correctedCoefficients` for the center `aN / 1600` and
the factor `kn / kd`, on pairs. -/
def correctedNumerator (i aN kn kd r : ℕ) : ℕ × ℕ :=
  let N := Convolution.sourcePairs i
  let M : ℕ × ℕ := (2 * i + 1, aN)
  cond (Nat.beq r 0) (pairSub (pairSmul (1600 * kd) N.n0) (pairSmul kn (pairMul M N.n1))) <|
  cond (Nat.beq r 1) (pairSub (pairSmul (1600 * kd) N.n1)
    (pairAdd (pairSmul (1600 * kn) N.n1) (pairSmul (2 * kn) (pairMul M N.n2)))) <|
  cond (Nat.beq r 2) (pairSub (pairSmul (1600 * kd) N.n2)
    (pairAdd (pairSmul (3200 * kn) N.n2) (pairSmul (3 * kn) (pairMul M N.n3))))
    (pairSub (pairSmul (1600 * kd) N.n3) (pairSmul (4800 * kn) N.n3))

/-- The common denominator `1600 kd D` of the corrected coefficients. -/
def correctedDenominator (kd : ℕ) : ℕ := 1600 * kd * Convolution.sourceDenominator

private theorem correctedCoefficients_eq {i : ℕ} (hi : i < 8000) {aN kn kd : ℕ} (hkd : 0 < kd)
    {a k : ℚ} (ha : a = (aN : ℚ) / 1600) (hk : k = (kn : ℚ) / kd) (r : Fin 4) :
    correctedCoefficients (sourceCoefficients ⟨i, hi⟩) (referenceMidpointQ ⟨i, hi⟩) a k r =
      (pairValue (correctedNumerator i aN kn kd r.val) : ℚ) / correctedDenominator kd := by
  obtain ⟨e₀, e₁, e₂, e₃⟩ := Convolution.pairValue_sourcePairs hi
  have hD : (Convolution.sourceDenominator : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    unfold Convolution.sourceDenominator GlobalReplay.denominator
    norm_num
  have hkd' : (kd : ℚ) ≠ 0 := by exact_mod_cast hkd.ne'
  have hc : ∀ r : Fin 4, sourceCoefficients ⟨i, hi⟩ r =
      (Convolution.sourceNumerator r i : ℚ) / Convolution.sourceDenominator := fun _ ↦ rfl
  have hM : ((pairValue (2 * i + 1, aN) : ℤ) : ℚ) = 2 * i + 1 - aN := by
    simp [pairValue]
  subst ha hk
  fin_cases r
  · change sourceCoefficients ⟨i, hi⟩ 0 - _ * (referenceMidpointQ ⟨i, hi⟩ - _) *
        sourceCoefficients ⟨i, hi⟩ 1 = _
    rw [hc, hc]
    change _ = ((pairValue (pairSub (pairSmul (1600 * kd) (Convolution.sourcePairs i).n0)
      (pairSmul kn (pairMul (2 * i + 1, aN) (Convolution.sourcePairs i).n1))) : ℤ) : ℚ) / _
    rw [pairValue_pairSub, pairValue_pairSmul, pairValue_pairSmul, pairValue_pairMul, e₀, e₁]
    push_cast
    rw [hM]
    simp only [referenceMidpointQ, correctedDenominator]
    push_cast
    field_simp
  · change (1 - _) * sourceCoefficients ⟨i, hi⟩ 1 - 2 * _ * (referenceMidpointQ ⟨i, hi⟩ - _) *
        sourceCoefficients ⟨i, hi⟩ 2 = _
    rw [hc, hc]
    change _ = ((pairValue (pairSub (pairSmul (1600 * kd) (Convolution.sourcePairs i).n1)
      (pairAdd (pairSmul (1600 * kn) (Convolution.sourcePairs i).n1)
        (pairSmul (2 * kn) (pairMul (2 * i + 1, aN) (Convolution.sourcePairs i).n2)))) : ℤ) : ℚ) /
      _
    rw [pairValue_pairSub, pairValue_pairAdd, pairValue_pairSmul, pairValue_pairSmul,
      pairValue_pairSmul, pairValue_pairMul, e₁, e₂]
    push_cast
    rw [hM]
    simp only [referenceMidpointQ, correctedDenominator]
    push_cast
    field_simp
    ring
  · change (1 - 2 * _) * sourceCoefficients ⟨i, hi⟩ 2 - 3 * _ *
        (referenceMidpointQ ⟨i, hi⟩ - _) * sourceCoefficients ⟨i, hi⟩ 3 = _
    rw [hc, hc]
    change _ = ((pairValue (pairSub (pairSmul (1600 * kd) (Convolution.sourcePairs i).n2)
      (pairAdd (pairSmul (3200 * kn) (Convolution.sourcePairs i).n2)
        (pairSmul (3 * kn) (pairMul (2 * i + 1, aN) (Convolution.sourcePairs i).n3)))) : ℤ) : ℚ) /
      _
    rw [pairValue_pairSub, pairValue_pairAdd, pairValue_pairSmul, pairValue_pairSmul,
      pairValue_pairSmul, pairValue_pairMul, e₂, e₃]
    push_cast
    rw [hM]
    simp only [referenceMidpointQ, correctedDenominator]
    push_cast
    field_simp
    ring
  · change (1 - 3 * _) * sourceCoefficients ⟨i, hi⟩ 3 = _
    rw [hc]
    change _ = ((pairValue (pairSub (pairSmul (1600 * kd) (Convolution.sourcePairs i).n3)
      (pairSmul (4800 * kn) (Convolution.sourcePairs i).n3)) : ℤ) : ℚ) / _
    rw [pairValue_pairSub, pairValue_pairSmul, pairValue_pairSmul, e₃]
    simp only [correctedDenominator]
    push_cast
    field_simp
    ring

/-- The ball of coefficient `r` of `correctedCoefficients` at precision `P`. -/
def coefficientBall (P i aN kn kd r : ℕ) : GridBall :=
  pairFracBall P (correctedNumerator i aN kn kd r) (correctedDenominator kd)

/-- The balls of `displacementCell`. -/
def displacementBalls (P : ℕ) : IntervalBalls := IntervalBalls.ofFracs P true 1 1600 false 1 1600

/-- The balls of `symmetricErrorInterval transferRadius`. -/
def transferErrorBalls (P : ℕ) : IntervalBalls :=
  ⟨(GridBall.ofFrac P false (8001 * GlobalReplay.residualBudget)
      (400 * GlobalReplay.denominator)).neg,
    GridBall.ofFrac P false (8001 * GlobalReplay.residualBudget) (400 * GlobalReplay.denominator)⟩

/-- The balls of `correctedCell i (aN / 1600) (kn / kd)` at precision `P`. -/
def correctedCellBalls (P i aN kn kd : ℕ) : IntervalBalls :=
  (((⟨coefficientBall P i aN kn kd 0, coefficientBall P i aN kn kd 0⟩ : IntervalBalls).add
    ((displacementBalls P).mul P
      ((⟨coefficientBall P i aN kn kd 1, coefficientBall P i aN kn kd 1⟩ : IntervalBalls).add
        ((displacementBalls P).mul P
          ((⟨coefficientBall P i aN kn kd 2, coefficientBall P i aN kn kd 2⟩ : IntervalBalls).add
            ((displacementBalls P).mul P
              ⟨coefficientBall P i aN kn kd 3, coefficientBall P i aN kn kd 3⟩))))))).add
    (transferErrorBalls P)

private theorem displacementBalls_encloses (P : ℕ) :
    (displacementBalls P).Encloses P displacementCell :=
  IntervalBalls.ofFracs_encloses (by norm_num [displacementCell, signedFrac])
    (by norm_num [displacementCell, signedFrac])

private theorem transferRadius_eq :
    transferRadius = signedFrac false (8001 * GlobalReplay.residualBudget)
      (400 * GlobalReplay.denominator) := by
  simp only [transferRadius, slopeErrorQ, signedFrac_false]
  push_cast
  field_simp
  ring

private theorem transferErrorBalls_encloses (P : ℕ) :
    (transferErrorBalls P).Encloses P
      (symmetricErrorInterval transferRadius transferRadius_nonneg) := by
  have h := GridBall.ofFrac_encloses_signedFrac P false (8001 * GlobalReplay.residualBudget)
    (400 * GlobalReplay.denominator)
  rw [← transferRadius_eq] at h
  exact ⟨GridBall.neg_encloses h, h⟩

private theorem coefficientBall_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) {aN kn kd : ℕ}
    (hkd : 0 < kd) {a k : ℚ} (ha : a = (aN : ℚ) / 1600) (hk : k = (kn : ℚ) / kd) (r : Fin 4) :
    (⟨coefficientBall P i aN kn kd r.val, coefficientBall P i aN kn kd r.val⟩ :
      IntervalBalls).Encloses P
        (const (correctedCoefficients (sourceCoefficients ⟨i, hi⟩) (referenceMidpointQ ⟨i, hi⟩)
          a k r)) := by
  have h := pairFracBall_encloses P (correctedNumerator i aN kn kd r.val) (correctedDenominator kd)
  rw [← correctedCoefficients_eq hi hkd ha hk r] at h
  exact ⟨h, h⟩

/-- `correctedCellBalls P i aN kn kd` encloses `correctedCell ⟨i, hi⟩ a k` when `a = aN / 1600`
and `k = kn / kd` with `0 < kd`. -/
theorem correctedCellBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) {aN kn kd : ℕ}
    (hkd : 0 < kd) {a k : ℚ} (ha : a = (aN : ℚ) / 1600) (hk : k = (kn : ℚ) / kd) :
    (correctedCellBalls P i aN kn kd).Encloses P (correctedCell ⟨i, hi⟩ a k) := by
  have hZ := displacementBalls_encloses P
  have h₀ := coefficientBall_encloses P hi hkd ha hk 0
  have h₁ := coefficientBall_encloses P hi hkd ha hk 1
  have h₂ := coefficientBall_encloses P hi hkd ha hk 2
  have h₃ := coefficientBall_encloses P hi hkd ha hk 3
  exact IntervalBalls.add_encloses (IntervalBalls.add_encloses h₀ (IntervalBalls.mul_encloses hZ
    (IntervalBalls.add_encloses h₁ (IntervalBalls.mul_encloses hZ
      (IntervalBalls.add_encloses h₂ (IntervalBalls.mul_encloses hZ h₃))))))
    (transferErrorBalls_encloses P)

/-- The balls of `originCell i`. -/
def originCellBalls (P i : ℕ) : IntervalBalls := correctedCellBalls P i 0 1 1

/-- The balls of `rightCell i`. -/
def rightCellBalls (P i : ℕ) : IntervalBalls := correctedCellBalls P i 16000 1 1

/-- The balls of `rightThirdCell i`. -/
def rightThirdCellBalls (P i : ℕ) : IntervalBalls := correctedCellBalls P i 16000 1 3

/-- `originCellBalls P i` encloses `originCell ⟨i, hi⟩`. -/
theorem originCellBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (originCellBalls P i).Encloses P (originCell ⟨i, hi⟩) :=
  correctedCellBalls_encloses P hi (by norm_num) (by norm_num) (by norm_num)

/-- `rightCellBalls P i` encloses `rightCell ⟨i, hi⟩`. -/
theorem rightCellBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (rightCellBalls P i).Encloses P (rightCell ⟨i, hi⟩) :=
  correctedCellBalls_encloses P hi (by norm_num) (by norm_num) (by norm_num)

/-- `rightThirdCellBalls P i` encloses `rightThirdCell ⟨i, hi⟩`. -/
theorem rightThirdCellBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 8000) :
    (rightThirdCellBalls P i).Encloses P (rightThirdCell ⟨i, hi⟩) :=
  correctedCellBalls_encloses P hi (by norm_num) (by norm_num) (by norm_num)

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
