/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.ArithmeticBalls
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Evaluation
import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls

/-!
# Balls for the reserve evaluation across the cutoff transition

The transition evaluator (`cutoff`, `cutoffDerivative`, `factor`, `weight`, `logarithm`,
`damping`, `interaction`, `reserve`) has mirrors on `InputsBalls` at precision `P` with the same
expressions. The cutoff envelopes of a transition cell are fractions of natural numbers, so
their balls (`cutoffBalls`) are exact, and the mirrors take them as an argument. An endpoint of
an interval product that is exactly zero, at a cutoff join or at a support join of the
desingularizing coordinate, is replaced by an exact zero (`mulExactZero`), so the even powers
that follow decide its sign. Each mirror encloses its exact interval (`reserveBalls_encloses`
and its neighbours), and `validCertain` decides the positive denominators of `Valid`
(`valid_of_validCertain`).
-/

@[expose] public section

open CAS.Numerics IntervalBalls CAS.Continuum

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

open DeGregorio.Profiles.NonlinearWeightBounds (encloses_of_eq)

/-- The ball encloses exactly zero: its center and its radius vanish. -/
def zeroCertain (a : GridBall) : Bool := a.ok && Nat.beq a.p a.n && Nat.beq a.e 0

/-- The lower endpoint of an interval product is zero: one factor has an endpoint zero and the
signs make every corner product of the same sign. -/
def productLoZero (S T : IntervalBalls) : Bool :=
  (zeroCertain S.lo && GridBall.nonnegCertain T.lo) ||
    (zeroCertain T.lo && GridBall.nonnegCertain S.lo) ||
    (zeroCertain S.hi && GridBall.nonposCertain T.hi) ||
    (zeroCertain T.hi && GridBall.nonposCertain S.hi)

/-- The upper endpoint of an interval product is zero. -/
def productHiZero (S T : IntervalBalls) : Bool :=
  (zeroCertain S.lo && GridBall.nonposCertain T.hi) ||
    (zeroCertain T.lo && GridBall.nonposCertain S.hi) ||
    (zeroCertain S.hi && GridBall.nonnegCertain T.lo) ||
    (zeroCertain T.hi && GridBall.nonnegCertain S.lo)

/-- The product of interval balls at precision `P`, with each endpoint that the balls show to be
exactly zero given as the exact ball of zero. -/
def mulExactZero (P : ℕ) (S T : IntervalBalls) : IntervalBalls :=
  let R := S.mul P T
  ⟨cond (productLoZero S T) (GridBall.ofNat P 0) R.lo,
    cond (productHiZero S T) (GridBall.ofNat P 0) R.hi⟩

/-- The balls of `cutoff (inputs i)` for a transition cell `i`: the envelopes
`(4199 - i) / 1000` and `min 1000 (4800 - i) / 1000`, exact. -/
def cutoffBalls (P i : ℕ) : IntervalBalls :=
  ofFracs P false (4199 - i) 1000 false (min 1000 (4800 - i)) 1000

/-- The balls of `transitionCoordinate s`. -/
def transitionCoordinateBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  mulExactZero P (S.x.sub (const P 4)) ((const P 6).sub S.x)

/-- The balls of `cutoffNumerator s`. -/
def cutoffNumeratorBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  (constMul 12 ((const P 4).sub (constMul 2 (transitionCoordinateBalls P S)))).mul P
    ((transitionCoordinateBalls P S).powNat P 2)

/-- The balls of `cutoffDenominator s`. -/
def cutoffDenominatorBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  ((constMul 48 ((transitionCoordinateBalls P S).powNat P 4)).add
    ((constMul 48 ((const P 1).sub (transitionCoordinateBalls P S))).mul P
      ((transitionCoordinateBalls P S).powNat P 2))).add
    (constMul 16 (((const P 1).sub (transitionCoordinateBalls P S)).powNat P 2))

/-- The ball of `cutoffDerivativeCap s`. -/
def cutoffDerivativeCapBall (P : ℕ) (S : InputsBalls) : GridBall :=
  GridBall.max (GridBall.ofNat P 0) (GridBall.min (GridBall.ofFrac P false 4 5)
    (divPositiveOrZero P (cutoffNumeratorBalls P S) (cutoffDenominatorBalls P S)).hi)

/-- The balls of `cutoffDerivative s`. -/
def cutoffDerivativeBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  ⟨(cutoffDerivativeCapBall P S).neg, GridBall.ofNat P 0⟩

/-- The balls of `factor s`, for balls `C` of `cutoff s`. -/
def factorBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  S.f.sub (((S.slopeFactor P false).add (C.mul P
    ((S.slopeFactor P true).sub (S.slopeFactor P false)))).mul P S.p)

/-- The balls of `factorDerivative s`, for balls `C` of `cutoff s`. -/
def factorDerivativeBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  ((cutoffDerivativeBalls P S).mul P
    (((S.slopeFactor P false).sub (S.slopeFactor P true)).mul P S.p)).add
    ((S.factorDerivative P false).add (C.mul P
      ((S.factorDerivative P true).sub (S.factorDerivative P false))))

/-- The balls of `weightDenominator s`. -/
def weightDenominatorBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  ((S.x.powNat P 3).mul P (S.gap P)).mul P (factorBalls P S C).neg

/-- The balls of `weight s`. -/
def weightBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  divPositiveOrZero P (S.kernel P) (weightDenominatorBalls P S C)

/-- The balls of `logarithm s`. -/
def logarithmBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  (((divPositiveOrZero P (S.kernelDerivative P) (S.kernel P)).sub
    (divPositiveOrZero P (const P 3) S.x)).add
    (divPositiveOrZero P (constMul 2 S.x) (S.gap P))).add
      (divPositiveOrZero P (factorDerivativeBalls P S C) (factorBalls P S C).neg)

/-- The balls of `damping s`. -/
def dampingBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  (constMul (3 / 2) (S.c.add S.v)).add
    ((constMul (1 / 2) ((S.c.mul P S.x).add S.u)).mul P (logarithmBalls P S C))

/-- The balls of `multiplierTerm s`. -/
def multiplierTermBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  (constMul (3 / 50) ((mulExactZero P ((S.x.powNat P 3).mul P S.p) C).powNat P 2)).add
    (constMul (625 / 126) ((mulExactZero P (((S.x.sub (const P 10)).powNat P 2).mul P S.p)
      ((const P 1).sub C)).powNat P 2))

/-- The balls of `interaction s`. -/
def interactionBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  (divPositiveOrZero P (S.kernelTerms P) (weightBalls P S C)).add
    ((multiplierTermBalls P S C).mul P (weightBalls P S C))

/-- The balls of `reserve s`. -/
def reserveBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  ((dampingBalls P S C).neg.sub (interactionBalls P S C)).sub (const P (3 / 10))

/-- Every denominator of `Valid` is certainly positive. -/
def validCertain (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : Bool :=
  GridBall.posCertain (cutoffDenominatorBalls P S).lo &&
    GridBall.posCertain (weightDenominatorBalls P S C).lo && GridBall.posCertain (S.kernel P).lo &&
    GridBall.posCertain S.x.lo && GridBall.posCertain (S.gap P).lo &&
    GridBall.posCertain (factorBalls P S C).neg.lo && GridBall.posCertain (S.x.powNat P 4).lo &&
    GridBall.posCertain ((S.x.sub (const P 10)).powNat P 2).lo &&
    GridBall.posCertain ((S.x.add (const P 10)).powNat P 2).lo &&
    GridBall.posCertain (weightBalls P S C).lo

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {s : Inputs} {C : IntervalBalls}

private theorem eq_zero_of_zeroCertain {a : GridBall} {x : ℚ} (ha : a.Encloses P x)
    (h : zeroCertain a = true) : x = 0 := by
  simp only [zeroCertain, Bool.and_eq_true, Nat.beq_eq] at h
  have h1 := ha h.1.1
  simp only [GridBall.center, h.1.2, h.2, sub_self, Int.cast_zero, sub_zero,
    Nat.cast_zero] at h1
  have hP : (0 : ℚ) < 2 ^ P := by positivity
  have h0 : x * 2 ^ P = 0 := abs_nonpos_iff.mp h1
  exact (mul_eq_zero.mp h0).resolve_right hP.ne'

/-- The lower endpoint of a product vanishes when a factor has a vanishing endpoint and every
corner product is nonnegative. -/
private theorem mul_lo_eq_zero {I J : RationalInterval}
    (h : (I.lo = 0 ∧ 0 ≤ J.lo) ∨ (J.lo = 0 ∧ 0 ≤ I.lo) ∨ (I.hi = 0 ∧ J.hi ≤ 0) ∨
      (J.hi = 0 ∧ I.hi ≤ 0)) : (I.mul J).lo = 0 := by
  have hI := I.hle
  have hJ := J.hle
  rw [RationalInterval.mul_lo]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine le_antisymm ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by rw [h₁, zero_mul]))) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> nlinarith
  · refine le_antisymm ((min_le_left _ _).trans ((min_le_left _ _).trans
      (by rw [h₁, mul_zero]))) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> nlinarith
  · refine le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans
      (by rw [h₁, zero_mul]))) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> nlinarith
  · refine le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans
      (by rw [h₁, mul_zero]))) (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;> nlinarith

/-- The upper endpoint of a product vanishes when a factor has a vanishing endpoint and every
corner product is nonpositive. -/
private theorem mul_hi_eq_zero {I J : RationalInterval}
    (h : (I.lo = 0 ∧ J.hi ≤ 0) ∨ (J.lo = 0 ∧ I.hi ≤ 0) ∨ (I.hi = 0 ∧ 0 ≤ J.lo) ∨
      (J.hi = 0 ∧ 0 ≤ I.lo)) : (I.mul J).hi = 0 := by
  have hI := I.hle
  have hJ := J.hle
  rw [RationalInterval.mul_hi]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine le_antisymm (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ((le_max_left _ _).trans'
      ((le_max_left _ _).trans' (by rw [h₁, zero_mul]))) <;> nlinarith
  · refine le_antisymm (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ((le_max_left _ _).trans'
      ((le_max_left _ _).trans' (by rw [h₁, mul_zero]))) <;> nlinarith
  · refine le_antisymm (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ((le_max_right _ _).trans'
      ((le_max_right _ _).trans' (by rw [h₁, zero_mul]))) <;> nlinarith
  · refine le_antisymm (max_le (max_le ?_ ?_) (max_le ?_ ?_)) ((le_max_right _ _).trans'
      ((le_max_right _ _).trans' (by rw [h₁, mul_zero]))) <;> nlinarith

private theorem mulExactZero_encloses {A B : IntervalBalls} {I J : RationalInterval}
    (hA : A.Encloses P I) (hB : B.Encloses P J) :
    (mulExactZero P A B).Encloses P (I.mul J) := by
  have hR := mul_encloses hA hB
  have h₀ := encloses_of_eq (GridBall.ofNat_encloses P 0) Nat.cast_zero
  refine ⟨?_, ?_⟩
  · change (cond (productLoZero A B) (GridBall.ofNat P 0) (A.mul P B).lo).Encloses P _
    cases hz : productLoZero A B
    · exact hR.1
    · rw [mul_lo_eq_zero]
      · exact h₀
      simp only [productLoZero, Bool.or_eq_true, Bool.and_eq_true] at hz
      rcases hz with ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
      · exact Or.inl ⟨eq_zero_of_zeroCertain hA.1 h₁, GridBall.nonneg_of_nonnegCertain hB.1 h₂⟩
      · exact Or.inr (Or.inl ⟨eq_zero_of_zeroCertain hB.1 h₁,
          GridBall.nonneg_of_nonnegCertain hA.1 h₂⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨eq_zero_of_zeroCertain hA.2 h₁,
          GridBall.nonpos_of_nonposCertain hB.2 h₂⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨eq_zero_of_zeroCertain hB.2 h₁,
          GridBall.nonpos_of_nonposCertain hA.2 h₂⟩))
  · change (cond (productHiZero A B) (GridBall.ofNat P 0) (A.mul P B).hi).Encloses P _
    cases hz : productHiZero A B
    · exact hR.2
    · rw [mul_hi_eq_zero]
      · exact h₀
      simp only [productHiZero, Bool.or_eq_true, Bool.and_eq_true] at hz
      rcases hz with ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩
      · exact Or.inl ⟨eq_zero_of_zeroCertain hA.1 h₁, GridBall.nonpos_of_nonposCertain hB.2 h₂⟩
      · exact Or.inr (Or.inl ⟨eq_zero_of_zeroCertain hB.1 h₁,
          GridBall.nonpos_of_nonposCertain hA.2 h₂⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨eq_zero_of_zeroCertain hA.2 h₁,
          GridBall.nonneg_of_nonnegCertain hB.1 h₂⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨eq_zero_of_zeroCertain hB.2 h₁,
          GridBall.nonneg_of_nonnegCertain hA.1 h₂⟩))

/-- `cutoffBalls P i` encloses `cutoff (inputs i)` on a transition cell, `3200 ≤ i < 4800`. -/
theorem cutoffBalls_encloses (P : ℕ) {i : Fin 8000} (h₁ : 3200 ≤ i.val) (h₂ : i.val < 4800) :
    (cutoffBalls P i.val).Encloses P (cutoff (inputs i)) := by
  have hi : (i.val : ℚ) < 4800 := by exact_mod_cast h₂
  have hi' : (3200 : ℚ) ≤ i.val := by exact_mod_cast h₁
  have hlo : max 0 (1 - (4 / 5) * (((i.val : ℚ) + 1) / 800 - 4)) =
      signedFrac false (4199 - i.val) 1000 := by
    simp only [signedFrac_false]
    rcases le_or_gt i.val 4199 with h | h
    · have hc : (i.val : ℚ) ≤ 4199 := by exact_mod_cast h
      rw [Nat.cast_sub h, max_eq_right (by linarith)]
      push_cast
      ring
    · have hc : (4199 : ℚ) < i.val := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h.le, max_eq_left (by linarith)]
      simp
  have hhi : min 1 ((4 / 5) * (6 - (i.val : ℚ) / 800)) =
      signedFrac false (min 1000 (4800 - i.val)) 1000 := by
    simp only [signedFrac_false]
    rcases le_or_gt i.val 3800 with h | h
    · have hc : (i.val : ℚ) ≤ 3800 := by exact_mod_cast h
      rw [Nat.min_eq_left (by omega), min_eq_left (by linarith)]
      norm_num
    · have hc : (3800 : ℚ) < i.val := by exact_mod_cast h
      rw [Nat.min_eq_right (by omega), Nat.cast_sub h₂.le, min_eq_right (by linarith)]
      push_cast
      ring
  have hmax : max (signedFrac false (4199 - i.val) 1000)
      (signedFrac false (min 1000 (4800 - i.val)) 1000) =
      signedFrac false (min 1000 (4800 - i.val)) 1000 := by
    apply max_eq_right
    simp only [signedFrac_false]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (le_min (by omega) (by omega) : 4199 - i.val ≤ min 1000 (4800 - i.val))
  refine ofFracs_encloses ?_ ?_
  · exact hlo
  · change max (max 0 (1 - (4 / 5) * (((i.val : ℚ) + 1) / 800 - 4)))
      (min 1 ((4 / 5) * (6 - (i.val : ℚ) / 800))) = _
    rw [hlo, hhi, hmax]

private theorem transitionCoordinateBalls_encloses (h : S.Encloses P s) :
    (transitionCoordinateBalls P S).Encloses P (transitionCoordinate s) :=
  mulExactZero_encloses (sub_encloses h.1 (const_encloses 4))
    (sub_encloses (const_encloses 6) h.1)

private theorem cutoffNumeratorBalls_encloses (h : S.Encloses P s) :
    (cutoffNumeratorBalls P S).Encloses P (cutoffNumerator s) := by
  have ht := transitionCoordinateBalls_encloses h
  exact mul_encloses (constMul_encloses (sub_encloses (const_encloses 4)
    (constMul_encloses ht 2)) 12) (powNat_encloses ht 2)

/-- `cutoffDenominatorBalls P S` encloses `cutoffDenominator s` when `S` encloses `s`. -/
theorem cutoffDenominatorBalls_encloses (h : S.Encloses P s) :
    (cutoffDenominatorBalls P S).Encloses P (cutoffDenominator s) := by
  have ht := transitionCoordinateBalls_encloses h
  have h₁ := sub_encloses (const_encloses 1) ht
  exact add_encloses (add_encloses (constMul_encloses (powNat_encloses ht 4) 48)
    (mul_encloses (constMul_encloses h₁ 48) (powNat_encloses ht 2)))
    (constMul_encloses (powNat_encloses h₁ 2) 16)

private theorem cutoffDerivativeCapBall_encloses (h : S.Encloses P s) :
    (cutoffDerivativeCapBall P S).Encloses P (cutoffDerivativeCap s) := by
  have h₀ := encloses_of_eq (GridBall.ofNat_encloses P 0) Nat.cast_zero
  have h₄ := encloses_of_eq (GridBall.ofFrac_encloses_signedFrac P false 4 5)
    (show signedFrac false 4 5 = (4 / 5 : ℚ) by norm_num [signedFrac])
  exact GridBall.max_encloses h₀ (GridBall.min_encloses h₄
    (divPositiveOrZero_encloses (cutoffNumeratorBalls_encloses h)
      (cutoffDenominatorBalls_encloses h)).2)

/-- `cutoffDerivativeBalls P S` encloses `cutoffDerivative s` when `S` encloses `s`. -/
theorem cutoffDerivativeBalls_encloses (h : S.Encloses P s) :
    (cutoffDerivativeBalls P S).Encloses P (cutoffDerivative s) :=
  ⟨GridBall.neg_encloses (cutoffDerivativeCapBall_encloses h),
    encloses_of_eq (GridBall.ofNat_encloses P 0) Nat.cast_zero⟩

/-- `factorBalls P S C` encloses `factor s` when `S` encloses `s` and `C` encloses `cutoff s`. -/
theorem factorBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (factorBalls P S C).Encloses P (factor s) :=
  sub_encloses h.2.1 (mul_encloses (add_encloses (InputsBalls.slopeFactor_encloses h false)
    (mul_encloses hC (sub_encloses
      (InputsBalls.slopeFactor_encloses h true) (InputsBalls.slopeFactor_encloses h false))))
    h.2.2.1)

/-- `factorDerivativeBalls P S C` encloses `factorDerivative s` when `S` encloses `s` and `C`
encloses `cutoff s`. -/
theorem factorDerivativeBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (factorDerivativeBalls P S C).Encloses P (factorDerivative s) :=
  add_encloses (mul_encloses (cutoffDerivativeBalls_encloses h)
    (mul_encloses (sub_encloses (InputsBalls.slopeFactor_encloses h false)
      (InputsBalls.slopeFactor_encloses h true)) h.2.2.1))
    (add_encloses (InputsBalls.factorDerivative_encloses h false)
      (mul_encloses hC
        (sub_encloses (InputsBalls.factorDerivative_encloses h true)
          (InputsBalls.factorDerivative_encloses h false))))

/-- `weightDenominatorBalls P S C` encloses `weightDenominator s` when `S` encloses `s` and `C`
encloses `cutoff s`. -/
theorem weightDenominatorBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (weightDenominatorBalls P S C).Encloses P (weightDenominator s) :=
  mul_encloses (mul_encloses (powNat_encloses h.1 3) (InputsBalls.gap_encloses h))
    (neg_encloses (factorBalls_encloses h hC))

/-- `weightBalls P S C` encloses `weight s` when `S` encloses `s` and `C` encloses `cutoff s`. -/
theorem weightBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (weightBalls P S C).Encloses P (weight s) :=
  divPositiveOrZero_encloses (InputsBalls.kernel_encloses h)
    (weightDenominatorBalls_encloses h hC)

/-- `logarithmBalls P S C` encloses `logarithm s` when `S` encloses `s` and `C` encloses
`cutoff s`. -/
theorem logarithmBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (logarithmBalls P S C).Encloses P (logarithm s) :=
  add_encloses (add_encloses (sub_encloses
    (divPositiveOrZero_encloses (InputsBalls.kernelDerivative_encloses h)
      (InputsBalls.kernel_encloses h))
    (divPositiveOrZero_encloses (const_encloses 3) h.1))
    (divPositiveOrZero_encloses (constMul_encloses h.1 2) (InputsBalls.gap_encloses h)))
    (divPositiveOrZero_encloses (factorDerivativeBalls_encloses h hC)
      (neg_encloses (factorBalls_encloses h hC)))

/-- `dampingBalls P S C` encloses `damping s` when `S` encloses `s` and `C` encloses `cutoff s`. -/
theorem dampingBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (dampingBalls P S C).Encloses P (damping s) :=
  add_encloses (constMul_encloses (add_encloses h.2.2.2.2.2.2 h.2.2.2.2.2.1) _)
    (mul_encloses (constMul_encloses (add_encloses (mul_encloses h.2.2.2.2.2.2 h.1)
      h.2.2.2.2.1) _) (logarithmBalls_encloses h hC))

/-- `multiplierTermBalls P S C` encloses `multiplierTerm s` when `S` encloses `s` and `C`
encloses `cutoff s`. -/
theorem multiplierTermBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (multiplierTermBalls P S C).Encloses P (multiplierTerm s) :=
  add_encloses (constMul_encloses (powNat_encloses (mulExactZero_encloses (mul_encloses
    (powNat_encloses h.1 3) h.2.2.1) hC) 2) _)
    (constMul_encloses (powNat_encloses (mulExactZero_encloses (mul_encloses
      (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h.2.2.1)
      (sub_encloses (const_encloses 1) hC)) 2) _)

/-- `interactionBalls P S C` encloses `interaction s` when `S` encloses `s` and `C` encloses
`cutoff s`. -/
theorem interactionBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (interactionBalls P S C).Encloses P (interaction s) :=
  add_encloses (divPositiveOrZero_encloses (InputsBalls.kernelTerms_encloses h)
    (weightBalls_encloses h hC))
    (mul_encloses (multiplierTermBalls_encloses h hC) (weightBalls_encloses h hC))

/-- `reserveBalls P S C` encloses `reserve s` when `S` encloses `s` and `C` encloses
`cutoff s`. -/
theorem reserveBalls_encloses (h : S.Encloses P s) (hC : C.Encloses P (cutoff s)) :
    (reserveBalls P S C).Encloses P (reserve s) :=
  sub_encloses (sub_encloses (neg_encloses (dampingBalls_encloses h hC))
    (interactionBalls_encloses h hC)) (const_encloses _)

/-- When `S` encloses `s` and `C` encloses `cutoff s`, a true `validCertain P S C` proves
`Valid s`. -/
theorem valid_of_validCertain (h : S.Encloses P s) (hC : C.Encloses P (cutoff s))
    (hv : validCertain P S C = true) : Valid s := by
  simp only [validCertain, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩ := hv
  exact ⟨lo_pos_of (cutoffDenominatorBalls_encloses h) h₁,
    lo_pos_of (weightDenominatorBalls_encloses h hC) h₂,
    lo_pos_of (InputsBalls.kernel_encloses h) h₃,
    lo_pos_of h.1 h₄, lo_pos_of (InputsBalls.gap_encloses h) h₅,
    lo_pos_of (neg_encloses (factorBalls_encloses h hC)) h₆,
    lo_pos_of (powNat_encloses h.1 4) h₇,
    lo_pos_of (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h₈,
    lo_pos_of (powNat_encloses (add_encloses h.1 (const_encloses 10)) 2) h₉,
    lo_pos_of (weightBalls_encloses h hC) h₁₀⟩

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
