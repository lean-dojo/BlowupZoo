/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Derivative
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.TableBalls
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.EvaluationBalls
public import CAS.Numerics.IntervalBallsSquare

/-!
# Balls of the cutoff derivative ranges on the paper panels

`derivativePanelBalls P i` evaluates `derivativePanelRange i` on balls at precision `P`: the
rational majorant through the transition mirrors, the logistic formula through the cutoff
balls, and their intersection when the balls decide its condition
(`derivativePanelBalls_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open CAS.Numerics CAS.Continuum RationalInterval ReserveCells

/-- The balls of `coordinate i` at precision `P`. -/
def coordinateBalls (P i : ℕ) : IntervalBalls :=
  IntervalBalls.ofFracs P false i 800 false (i + 1) 800

/-- The balls of `globalDerivativeRange`. -/
def globalDerivativeBalls (P : ℕ) : IntervalBalls := IntervalBalls.ofFracs P true 4 5 false 0 1

/-- The input balls of the cutoff majorant on panel `i`: the coordinate and zeros. -/
def coordinateInputsBalls (P i : ℕ) : InputsBalls :=
  ⟨coordinateBalls P i, IntervalBalls.const P 0, IntervalBalls.const P 0, IntervalBalls.const P 0,
    IntervalBalls.const P 0, IntervalBalls.const P 0, IntervalBalls.const P 0⟩

/-- The balls of `majorantDerivativeRange i`. -/
def majorantDerivativeBalls (P i : ℕ) : IntervalBalls :=
  cond (Nat.ble 3200 i && Nat.blt i 4800)
    (cond (GridBall.posCertain (Transition.cutoffDenominatorBalls P (coordinateInputsBalls P i)).lo)
      (Transition.cutoffDerivativeBalls P (coordinateInputsBalls P i))
      (cond (GridBall.nonposCertain
          (Transition.cutoffDenominatorBalls P (coordinateInputsBalls P i)).lo)
        (globalDerivativeBalls P) IntervalBalls.invalid))
    (globalDerivativeBalls P)

/-- The balls of `squaredDistanceRange i a`. -/
def squaredDistanceBalls (P i : ℕ) (a : ℚ) : IntervalBalls :=
  IntervalBalls.sqAny P ((coordinateBalls P i).sub (IntervalBalls.const P a))

/-- The balls of `logisticDerivativeRange i`. -/
def logisticDerivativeBalls (P i : ℕ) : IntervalBalls :=
  ((IntervalBalls.const P (1 / 4)).sub (IntervalBalls.sqAny P
      ((panelRangeBalls P i).sub (IntervalBalls.const P (1 / 2))))).neg.mul P
    ((IntervalBalls.divPositiveOrZero P (IntervalBalls.const P 1) (squaredDistanceBalls P i 4)).add
      (IntervalBalls.divPositiveOrZero P (IntervalBalls.const P 1) (squaredDistanceBalls P i 6)))

/-- The balls of an intersection: the larger lower and the smaller upper endpoint. -/
def intersectBalls (A B : IntervalBalls) : IntervalBalls :=
  ⟨GridBall.max A.lo B.lo, GridBall.min A.hi B.hi⟩

/-- The balls of `derivativePanelRange i`. -/
def derivativePanelBalls (P i : ℕ) : IntervalBalls :=
  cond (Nat.blt i 3200 || Nat.ble 4800 i) (IntervalBalls.const P 0) <|
    cond (Nat.blt 3200 i && Nat.blt (i + 1) 4800)
      (cond (GridBall.posCertain (squaredDistanceBalls P i 4).lo &&
          GridBall.posCertain (squaredDistanceBalls P i 6).lo)
        (cond (GridBall.leCertain
            (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).lo
            (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).hi)
          (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i))
          (cond (GridBall.ltCertain
              (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).hi
              (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).lo)
            (majorantDerivativeBalls P i) IntervalBalls.invalid))
        (cond (GridBall.nonposCertain (squaredDistanceBalls P i 4).lo ||
            GridBall.nonposCertain (squaredDistanceBalls P i 6).lo)
          (majorantDerivativeBalls P i) IntervalBalls.invalid))
      (majorantDerivativeBalls P i)

/-! ### Enclosures -/

private theorem coordinateBalls_encloses (P i : ℕ) :
    (coordinateBalls P i).Encloses P (coordinate i) :=
  IntervalBalls.ofFracs_encloses (by simp [coordinate, signedFrac])
    (by simp [coordinate, signedFrac])

private theorem globalDerivativeBalls_encloses (P : ℕ) :
    (globalDerivativeBalls P).Encloses P globalDerivativeRange :=
  IntervalBalls.ofFracs_encloses (by norm_num [globalDerivativeRange, signedFrac])
    (by norm_num [globalDerivativeRange, signedFrac])

private theorem coordinateInputsBalls_encloses (P i : ℕ) :
    (coordinateInputsBalls P i).Encloses P
      ⟨coordinate i, const 0, const 0, const 0, const 0, const 0, const 0⟩ :=
  ⟨coordinateBalls_encloses P i, IntervalBalls.const_encloses 0, IntervalBalls.const_encloses 0,
    IntervalBalls.const_encloses 0, IntervalBalls.const_encloses 0,
    IntervalBalls.const_encloses 0, IntervalBalls.const_encloses 0⟩

private theorem majorantDerivativeBalls_encloses (P i : ℕ) :
    (majorantDerivativeBalls P i).Encloses P (majorantDerivativeRange i) := by
  have hS := coordinateInputsBalls_encloses P i
  have hD := Transition.cutoffDenominatorBalls_encloses hS
  unfold majorantDerivativeBalls majorantDerivativeRange
  dsimp only
  by_cases h₁ : 3200 ≤ i ∧ i < 4800
  · rw [show (Nat.ble 3200 i && Nat.blt i 4800) = true by
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact h₁, Bool.cond_true,
      ite_eq_left h₁]
    cases h₂ : GridBall.posCertain
        (Transition.cutoffDenominatorBalls P (coordinateInputsBalls P i)).lo
    · rw [Bool.cond_false]
      cases h₃ : GridBall.nonposCertain
          (Transition.cutoffDenominatorBalls P (coordinateInputsBalls P i)).lo
      · rw [Bool.cond_false]
        exact IntervalBalls.invalid_encloses _
      · rw [Bool.cond_true, ite_eq_right (not_lt.mpr (GridBall.nonpos_of_nonposCertain hD.1 h₃))]
        exact globalDerivativeBalls_encloses P
    · rw [Bool.cond_true, ite_eq_left (GridBall.pos_of_posCertain hD.1 h₂)]
      exact Transition.cutoffDerivativeBalls_encloses hS
  · rw [show (Nat.ble 3200 i && Nat.blt i 4800) = false by
      rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
      exact h₁, Bool.cond_false, ite_eq_right h₁]
    exact globalDerivativeBalls_encloses P

private theorem squaredDistanceBalls_encloses (P i : ℕ) (a : ℚ) :
    (squaredDistanceBalls P i a).Encloses P (squaredDistanceRange i a) :=
  IntervalBalls.sqAny_encloses
    (IntervalBalls.sub_encloses (coordinateBalls_encloses P i) (IntervalBalls.const_encloses a))

private theorem logisticDerivativeBalls_encloses (P i : ℕ) :
    (logisticDerivativeBalls P i).Encloses P (logisticDerivativeRange i) :=
  IntervalBalls.mul_encloses (IntervalBalls.neg_encloses (IntervalBalls.sub_encloses
      (IntervalBalls.const_encloses _) (IntervalBalls.sqAny_encloses (IntervalBalls.sub_encloses
        (panelRangeBalls_encloses P i) (IntervalBalls.const_encloses _)))))
    (IntervalBalls.add_encloses
      (IntervalBalls.divPositiveOrZero_encloses (IntervalBalls.const_encloses 1)
        (squaredDistanceBalls_encloses P i 4))
      (IntervalBalls.divPositiveOrZero_encloses (IntervalBalls.const_encloses 1)
        (squaredDistanceBalls_encloses P i 6)))

/-- The ends of `intersectBalls A B` enclose `max I.lo J.lo` and `min I.hi J.hi` when `A`
encloses `I` and `B` encloses `J`. -/
theorem intersectBalls_encloses {P : ℕ} {A B : IntervalBalls} {I J : RationalInterval}
    (hA : A.Encloses P I) (hB : B.Encloses P J) :
    (intersectBalls A B).lo.Encloses P (max I.lo J.lo) ∧
      (intersectBalls A B).hi.Encloses P (min I.hi J.hi) :=
  ⟨GridBall.max_encloses hA.1 hB.1, GridBall.min_encloses hA.2 hB.2⟩

/-- `derivativePanelBalls P i` encloses `derivativePanelRange i`. -/
theorem derivativePanelBalls_encloses (P i : ℕ) :
    (derivativePanelBalls P i).Encloses P (derivativePanelRange i) := by
  have hc := majorantDerivativeBalls_encloses P i
  have hf := logisticDerivativeBalls_encloses P i
  have h4 := squaredDistanceBalls_encloses P i 4
  have h6 := squaredDistanceBalls_encloses P i 6
  have hK := intersectBalls_encloses hc hf
  unfold derivativePanelBalls derivativePanelRange
  by_cases h₀ : i < 3200 ∨ 4800 ≤ i
  · rw [show (Nat.blt i 3200 || Nat.ble 4800 i) = true by
      simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]; exact h₀, Bool.cond_true,
      ite_eq_left h₀]
    exact IntervalBalls.const_encloses 0
  rw [show (Nat.blt i 3200 || Nat.ble 4800 i) = false by
    rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
    exact h₀, Bool.cond_false, ite_eq_right h₀]
  dsimp only
  by_cases h₁ : 3200 < i ∧ i + 1 < 4800
  · rw [show (Nat.blt 3200 i && Nat.blt (i + 1) 4800) = true by
      simp only [Bool.and_eq_true, Nat.blt_eq]; exact h₁, Bool.cond_true]
    cases h₂ : GridBall.posCertain (squaredDistanceBalls P i 4).lo &&
        GridBall.posCertain (squaredDistanceBalls P i 6).lo
    · rw [Bool.cond_false]
      cases h₃ : GridBall.nonposCertain (squaredDistanceBalls P i 4).lo ||
          GridBall.nonposCertain (squaredDistanceBalls P i 6).lo
      · rw [Bool.cond_false]
        exact IntervalBalls.invalid_encloses _
      · rw [Bool.cond_true]
        simp only [Bool.or_eq_true] at h₃
        have hn : ¬ (0 < (squaredDistanceRange i 4).lo ∧ 0 < (squaredDistanceRange i 6).lo) := by
          rintro ⟨p₄, p₆⟩
          rcases h₃ with h | h
          · exact absurd (GridBall.nonpos_of_nonposCertain h4.1 h) (not_le.mpr p₄)
          · exact absurd (GridBall.nonpos_of_nonposCertain h6.1 h) (not_le.mpr p₆)
        rw [ite_eq_right (fun h ↦ hn ⟨h.2.2.1, h.2.2.2⟩)]
        exact hc
    · rw [Bool.cond_true]
      simp only [Bool.and_eq_true] at h₂
      rw [ite_eq_left ⟨h₁.1, h₁.2, GridBall.pos_of_posCertain h4.1 h₂.1,
        GridBall.pos_of_posCertain h6.1 h₂.2⟩]
      cases h₃ : GridBall.leCertain
          (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).lo
          (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).hi
      · rw [Bool.cond_false]
        cases h₄ : GridBall.ltCertain
            (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).hi
            (intersectBalls (majorantDerivativeBalls P i) (logisticDerivativeBalls P i)).lo
        · rw [Bool.cond_false]
          exact IntervalBalls.invalid_encloses _
        · rw [Bool.cond_true, dite_eq_right (not_le.mpr (GridBall.lt_of_ltCertain hK.2 hK.1 h₄))]
          exact hc
      · rw [Bool.cond_true, dite_eq_left (GridBall.le_of_leCertain hK.1 hK.2 h₃)]
        exact ⟨by rw [intersect_lo]; exact hK.1, by rw [intersect_hi]; exact hK.2⟩
  · rw [show (Nat.blt 3200 i && Nat.blt (i + 1) 4800) = false by
      rw [Bool.eq_false_iff]; simp only [ne_eq, Bool.and_eq_true, Nat.blt_eq]; exact h₁,
      Bool.cond_false, ite_eq_right (fun h ↦ h₁ ⟨h.1, h.2.1⟩)]
    exact hc

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
