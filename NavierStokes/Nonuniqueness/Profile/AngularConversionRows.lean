/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateSeparable
public import PDE.Analysis.SpecialFunctions.Legendre.CosineSeriesInteger
public import CAS.Numerics.NatLiteral
public import CAS.Numerics.PackedSlots

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import PDE.Analysis.SpecialFunctions.Legendre.CosineSeriesInteger -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The angular conversion over a common denominator

The coefficient of `cos (2jθ)` in the even Legendre polynomial `P_{2(l+1)} (cos θ)` is the
integer `c_j C(2(l+1+j), l+1+j) C(2(l+1-j), l+1-j)` over `2 ^ (4(l+1))` (`c_0 = 1`, else `2`).
Over the common denominator `2 ^ (4L)` of `l < L` it is the natural number
`conversionNumerator L l j` (`evenAngularConversion_eq_conversionNumerator`), and the scalar
and polar angular tables evaluate with replaced modes to the corresponding sums over `j`
(`approxEval_scalarAngularTable`, `approxEval_polarAngularTable`).

For kernel loops the numerators of `L = 150` are stored in `150` rows of `151` biased slots of
`840` bits (`conversionLiteral150`), computed from a table of central binomial coefficients
(`centralBinomLiteral`); the certificate `Certificates.AngularConversionRows` compares both
literals with their definitions.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig

/-- The conversion numerator over `2 ^ (4L)`: `c_j C(2(N+j), N+j) C(2(N-j), N-j) 2^(4(L-N))`
with `N = l + 1`, and `0` for `j > N`. -/
def conversionNumerator (L l j : ℕ) : ℕ :=
  if j ≤ l + 1 then
    (if j = 0 then 1 else 2) * Nat.centralBinom (l + 1 + j) * Nat.centralBinom (l + 1 - j) *
      2 ^ (4 * L - 4 * (l + 1))
  else 0

/-- The rational even-mode conversion coefficient is its natural numerator divided by `2^(4L)`. -/
theorem evenAngularConversion_eq_conversionNumerator {L : ℕ} (l : Fin L) (j : Fin (L + 1)) :
    evenAngularConversion L l j = (conversionNumerator L l j : ℚ) / 2 ^ (4 * L) := by
  rw [evenAngularConversion, evenCosineCoefficient_eq_centralBinom, conversionNumerator]
  have hl := l.isLt
  set n : ℕ := (l : ℕ)
  have h4 : (2 : ℚ) ^ (4 * L) = 2 ^ (4 * (n + 1)) * 2 ^ (4 * L - 4 * (n + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  by_cases h : (j : ℕ) ≤ n + 1
  · simp only [h, ↓reduceIte]
    rw [h4]
    push_cast
    field_simp
  · simp only [h, ↓reduceIte, Nat.cast_zero, zero_div]

/-- Replacing angular modes evaluates the scalar table as its even cosine conversion series at scale
`2^(4L)`. -/
theorem approxEval_scalarAngularTable {L : ℕ} (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    (scalarAngularTable (R := ℚ) l).approxEval (trigModes 0) B =
      ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * B 0 (2 * j) := by
  rw [scalarAngularTable, approxEval_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [approxEval_monomial, evenAngularConversion_eq_conversionNumerator]
  simp [trigModes, trigMode]

/-- Replacing angular modes evaluates the polar table as its even sine conversion series weighted by
`2j`. -/
theorem approxEval_polarAngularTable {L : ℕ} (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    (polarAngularTable (R := ℚ) l).approxEval (trigModes 0) B =
      ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
        (2 * (j : ℝ) * B 1 (2 * j)) := by
  rw [polarAngularTable, approxEval_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [approxEval_monomial, evenAngularConversion_eq_conversionNumerator]
  simp [trigModes, trigMode]
  ring

/-! ### Stored numerators for `L = 150` -/

/-- The central binomial coefficients `C(2n, n)`, `n ≤ 302`, in slots of `640` bits. -/
def centralBinomLiteral : ℕ := nat_literal% (packSlots 640 303 centralBinomRec)

/-- The conversion numerator from the stored central binomial coefficients, natural-number
operations only. -/
def conversionNumeratorFast (L l j : ℕ) : ℕ :=
  cond (Nat.ble j (l + 1))
    (Nat.mul (Nat.mul (Nat.mul (cond (Nat.beq j 0) 1 2)
      (slot 640 (l + 1 + j) centralBinomLiteral)) (slot 640 (l + 1 - j) centralBinomLiteral))
      (Nat.shiftLeft 1 (Nat.sub (Nat.mul 4 L) (Nat.mul 4 (l + 1))))) 0

/-- The biased row of numerators of the angular index `l`, `151` slots of `840` bits. -/
def conversionRow150 (l : ℕ) : ℕ :=
  packSlots 840 151 fun j ↦ Nat.add (conversionNumeratorFast 150 l j) (slotBias 840)

/-- The rows `l < 150` of conversion numerators in one literal. -/
def conversionLiteral150 : ℕ :=
  nat_literal% (packSlots (840 * 151) 150 conversionRow150)

/-- Sound stored central binomial coefficients make the natural-only conversion program equal the
specified numerator within the table range. -/
theorem conversionNumeratorFast_eq {L l j : ℕ}
    (hcb : ∀ n < 303, slot 640 n centralBinomLiteral = centralBinomRec n)
    (hl : l + 1 + j < 303) :
    conversionNumeratorFast L l j = conversionNumerator L l j := by
  unfold conversionNumeratorFast conversionNumerator
  by_cases h : j ≤ l + 1
  · rw [show Nat.ble j (l + 1) = true from Nat.ble_eq.mpr h, Bool.cond_true,
      hcb _ hl, hcb _ (by omega), centralBinomRec_eq, centralBinomRec_eq]
    have hs : Nat.shiftLeft 1 ((Nat.mul 4 L).sub (Nat.mul 4 (l + 1))) =
        2 ^ (4 * L - 4 * (l + 1)) := by
      change 1 <<< (4 * L - 4 * (l + 1)) = _
      rw [Nat.shiftLeft_eq, one_mul]
    rw [hs]
    simp only [h, ↓reduceIte, Nat.mul_eq]
    by_cases h0 : j = 0
    · simp [h0]
    · rw [show Nat.beq j 0 = false from
        Bool.eq_false_iff.mpr fun e ↦ h0 (Nat.eq_of_beq_eq_true e)]
      simp [h0]
  · rw [show Nat.ble j (l + 1) = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.ble_eq.mp e),
      Bool.cond_false]
    simp [h]

end NavierStokes.SpectralProfile
