/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.RightRefinement
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Right.CertificateBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCellsBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.DerivativeBalls

/-!
# Balls for the refined right-collar factor and reserve

The definitions of `Refinement` (`remainderFactor`, `factor`, `weightDenominator`,
`scaledWeight`, `scaledLogarithm`, `damping`, `interaction`, `reserve`) have mirrors on the input
balls `S` of collar cell `j` at precision `P`. The intersection of two enclosures is followed
when the balls decide whether it is empty (`refineBalls_encloses`). Each mirror encloses its
exact interval (`reserveBalls_encloses` and its neighbours), and `validCertain` decides `Valid j`
(`valid_of_validCertain`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement

open CAS.Numerics IntervalBalls CAS.Continuum ReserveCells

/-- The balls of `if h : max I.lo J.lo ≤ min I.hi J.hi then I.intersect J h else I`, from balls
`A` of `I` and `B` of `J`. -/
def refineBalls (A B : IntervalBalls) : IntervalBalls :=
  cond (GridBall.leCertain (Cutoff.intersectBalls A B).lo (Cutoff.intersectBalls A B).hi)
    (Cutoff.intersectBalls A B)
    (cond (GridBall.ltCertain (Cutoff.intersectBalls A B).hi (Cutoff.intersectBalls A B).lo) A
      invalid)

private theorem refineBalls_encloses {P : ℕ} {A B : IntervalBalls} {I J : RationalInterval}
    (hA : A.Encloses P I) (hB : B.Encloses P J) :
    (refineBalls A B).Encloses P
      (if h : max I.lo J.lo ≤ min I.hi J.hi then I.intersect J h else I) := by
  have hK := Cutoff.intersectBalls_encloses hA hB
  unfold refineBalls
  cases h₁ : GridBall.leCertain (Cutoff.intersectBalls A B).lo (Cutoff.intersectBalls A B).hi
  · rw [Bool.cond_false]
    cases h₂ : GridBall.ltCertain (Cutoff.intersectBalls A B).hi (Cutoff.intersectBalls A B).lo
    · rw [Bool.cond_false]
      exact invalid_encloses _
    · rw [Bool.cond_true, dite_eq_right (not_le.mpr (GridBall.lt_of_ltCertain hK.2 hK.1 h₂))]
      exact hA
  · rw [Bool.cond_true, dite_eq_left (GridBall.le_of_leCertain hK.1 hK.2 h₁)]
    exact ⟨by rw [RationalInterval.intersect_lo]; exact hK.1,
      by rw [RationalInterval.intersect_hi]; exact hK.2⟩

/-- The balls of `remainderFactor j`. -/
def remainderFactorBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 ((constMul (2 / 3) S.p).sub (divPositiveOrZero P
    (ProfileCells.rightCellBalls P (7936 + j)) (Right.positiveDistanceBalls P S)))

/-- The balls of `factor j`. -/
def factorBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  refineBalls (Right.factorBalls P S j) (remainderFactorBalls P S j)

/-- The balls of `weightDenominator j`. -/
def weightDenominatorBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  ((S.x.powNat P 3).mul P (S.x.add (const P 10))).mul P (factorBalls P S j)

/-- The balls of `scaledWeight j`. -/
def scaledWeightBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (S.kernel P) (weightDenominatorBalls P S j))

/-- The balls of `scaledLogarithm j`. -/
def scaledLogarithmBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 ((((divPositiveOrZero P ((Right.distanceBalls P S).mul P
    (S.kernelDerivative P)) (S.kernel P)).sub
      (divPositiveOrZero P (constMul 3 (Right.distanceBalls P S)) S.x)).sub
        (divPositiveOrZero P (constMul 2 S.x) (S.x.add (const P 10)))).sub
          (divPositiveOrZero P (Right.factorDerivativeBalls P S) (factorBalls P S j)))

/-- The balls of `damping j`. -/
def dampingBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 ((constMul (3 / 2)
    ((normalizationBalls P).add (Convolution.firstCellBalls P (7936 + j)))).add
      ((constMul (1 / 2) ((normalizationBalls P).add (Right.velocityTailBalls P j))).mul P
        (scaledLogarithmBalls P S j)))

/-- The balls of `interaction j`. -/
def interactionBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 ((divPositiveOrZero P (Right.scaledKernelTermsBalls P S)
    (scaledWeightBalls P S j)).add
      (((constMul (625 / 126) ((Right.distanceBalls P S).powNat P 2)).mul P
        (S.p.powNat P 2)).mul P (scaledWeightBalls P S j)))

/-- The balls of `reserve j`. -/
def reserveBalls (P : ℕ) (S : InputsBalls) (j : ℕ) : IntervalBalls :=
  dyadicHull P 40 (((dampingBalls P S j).neg.sub (interactionBalls P S j)).sub (const P (3 / 10)))

/-- Every condition of `Valid j` holds certainly. -/
def validCertain (P : ℕ) (S : InputsBalls) (j : ℕ) : Bool :=
  GridBall.posCertain (Right.positiveDistanceBalls P S).lo &&
    GridBall.posCertain (factorBalls P S j).lo &&
    GridBall.posCertain (weightDenominatorBalls P S j).lo &&
    GridBall.posCertain (scaledWeightBalls P S j).lo

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {j : Fin 64}

private theorem remainderFactorBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (remainderFactorBalls P S j.val).Encloses P (remainderFactor j) :=
  dyadicHull_encloses (sub_encloses (constMul_encloses h.2.2.1 _)
    (divPositiveOrZero_encloses (ProfileCells.rightCellBalls_encloses P (by omega))
      (Right.positiveDistanceBalls_encloses h)))

private theorem factorBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (factorBalls P S j.val).Encloses P (factor j) :=
  refineBalls_encloses (Right.factorBalls_encloses h) (remainderFactorBalls_encloses h)

private theorem weightDenominatorBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (weightDenominatorBalls P S j.val).Encloses P (weightDenominator j) :=
  mul_encloses (mul_encloses (powNat_encloses h.1 3) (add_encloses h.1 (const_encloses 10)))
    (factorBalls_encloses h)

/-- `scaledWeightBalls P S j.val` encloses `scaledWeight j` when `S` encloses
`inputs (Right.cellIndex j)`. -/
theorem scaledWeightBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (scaledWeightBalls P S j.val).Encloses P (scaledWeight j) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (Right.numeratorBalls_encloses h)
    (weightDenominatorBalls_encloses h))

private theorem scaledLogarithmBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (scaledLogarithmBalls P S j.val).Encloses P (scaledLogarithm j) :=
  dyadicHull_encloses (sub_encloses (sub_encloses (sub_encloses
    (divPositiveOrZero_encloses (mul_encloses (Right.distanceBalls_encloses h)
      (Right.numeratorDerivativeBalls_encloses h)) (Right.numeratorBalls_encloses h))
    (divPositiveOrZero_encloses (constMul_encloses (Right.distanceBalls_encloses h) _) h.1))
    (divPositiveOrZero_encloses (constMul_encloses h.1 _) (add_encloses h.1 (const_encloses 10))))
    (divPositiveOrZero_encloses (Right.factorDerivativeBalls_encloses h) (factorBalls_encloses h)))

private theorem dampingBalls_encloses (hj : j.val < 63)
    (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (dampingBalls P S j.val).Encloses P (damping j) := by
  have hc : Convolution.closedFirstCell (Right.cellIndex j) =
      Convolution.firstCell (Right.cellIndex j) := by
    unfold Convolution.closedFirstCell
    rw [ite_eq_left (show (Right.cellIndex j).val < 7999 by change 7936 + j.val < 7999; omega)]
  unfold damping
  rw [hc]
  exact dyadicHull_encloses (add_encloses (constMul_encloses (add_encloses
    (normalizationBalls_encloses P) (Convolution.firstCellBalls_encloses P (Right.cellIndex j))) _)
    (mul_encloses (constMul_encloses (add_encloses (normalizationBalls_encloses P)
      (Right.velocityTailBalls_encloses P j.val)) _) (scaledLogarithmBalls_encloses h)))

private theorem interactionBalls_encloses (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (interactionBalls P S j.val).Encloses P (interaction j) :=
  dyadicHull_encloses (add_encloses (divPositiveOrZero_encloses
    (Right.scaledKernelTermsBalls_encloses h) (scaledWeightBalls_encloses h))
    (mul_encloses (mul_encloses (constMul_encloses
      (powNat_encloses (Right.distanceBalls_encloses h) 2) _) (powNat_encloses h.2.2.1 2))
      (scaledWeightBalls_encloses h)))

/-- For `j < 63`, `reserveBalls P S j.val` encloses `reserve j` when `S` encloses
`inputs (Right.cellIndex j)`. -/
theorem reserveBalls_encloses (hj : j.val < 63) (h : S.Encloses P (inputs (Right.cellIndex j))) :
    (reserveBalls P S j.val).Encloses P (reserve j) :=
  dyadicHull_encloses (sub_encloses (sub_encloses (neg_encloses (dampingBalls_encloses hj h))
    (interactionBalls_encloses h)) (const_encloses _))

/-- When `S` encloses `inputs (Right.cellIndex j)`, a true `validCertain P S j.val` proves
`Valid j`. -/
theorem valid_of_validCertain (h : S.Encloses P (inputs (Right.cellIndex j)))
    (hv : validCertain P S j.val = true) : Valid j := by
  simp only [validCertain, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hv
  exact ⟨lo_pos_of (Right.positiveDistanceBalls_encloses h) h₁,
    lo_pos_of (factorBalls_encloses h) h₂, lo_pos_of (weightDenominatorBalls_encloses h) h₃,
    lo_pos_of (scaledWeightBalls_encloses h) h₄⟩

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Refinement
