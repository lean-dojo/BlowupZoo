/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Evaluation
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.InputsBalls
public import CAS.Numerics.IntervalBallsSquare
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.EvaluationBalls

/-!
# Balls for the signed weight and reserve ranges on closed paper panels

The definitions of `Evaluation` (`factor`, `factorDerivative`, `weight`, `logarithm`, `damping`,
`multiplierTerm`, `interaction`, `reserve`) have mirrors on input balls `S`, cutoff balls `C` and
cutoff-derivative balls `D` at precision `P`, with the same expressions; each outward rounding
`compact` becomes `IntervalBalls.dyadicHull P 40`, and the squares in the multiplier term, which
vanish on the plateaus, use `sqAny`. The mirrors of `factor` and `weightDenominator` are
`ReserveCells.Transition.factorBalls` and `weightDenominatorBalls`, whose expressions are the same.
Each mirror encloses its exact interval when the balls enclose `inputs i`, `Cutoff.panelRange i` and
the derivative range (`reserveBalls_encloses` and its neighbours), and `validCertain` decides
`Valid i` (`valid_of_validCertain`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics IntervalBalls CAS.Continuum ReserveCells
open DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
  (factorBalls weightDenominatorBalls)

/-- The balls of `factorDerivative i χ'`. -/
def factorDerivativeBalls (P : ℕ) (S : InputsBalls) (C D : IntervalBalls) : IntervalBalls :=
  (D.mul P (((S.slopeFactor P false).sub (S.slopeFactor P true)).mul P S.p)).add
    ((S.factorDerivative P false).add
      (C.mul P ((S.factorDerivative P true).sub (S.factorDerivative P false))))

/-- The balls of `weight i`. -/
def weightBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (S.kernel P) (weightDenominatorBalls P S C))

/-- The balls of `logarithm i χ'`. -/
def logarithmBalls (P : ℕ) (S : InputsBalls) (C D : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 ((((divPositiveOrZero P (S.kernelDerivative P) (S.kernel P)).sub
    (divPositiveOrZero P (const P 3) S.x)).add
    (divPositiveOrZero P (constMul 2 S.x) (S.gap P))).add
      (divPositiveOrZero P (factorDerivativeBalls P S C D) (factorBalls P S C).neg))

/-- The balls of `damping i χ'`. -/
def dampingBalls (P : ℕ) (S : InputsBalls) (C D : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 ((constMul (3 / 2) (S.c.add S.v)).add
    ((constMul (1 / 2) ((S.c.mul P S.x).add S.u)).mul P (logarithmBalls P S C D)))

/-- The balls of `multiplierTerm i`. -/
def multiplierTermBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  (constMul (3 / 50) (sqAny P (((S.x.powNat P 3).mul P S.p).mul P C))).add
    (constMul (625 / 126)
      (sqAny P ((((S.x.sub (const P 10)).powNat P 2).mul P S.p).mul P ((const P 1).sub C))))

/-- The balls of `interaction i`. -/
def interactionBalls (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 ((divPositiveOrZero P (S.kernelTerms P) (weightBalls P S C)).add
    ((multiplierTermBalls P S C).mul P (weightBalls P S C)))

/-- The balls of `reserve i χ'`. -/
def reserveBalls (P : ℕ) (S : InputsBalls) (C D : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 ((((dampingBalls P S C D).neg.sub (interactionBalls P S C)).sub
    (const P (3 / 10))))

/-- Every denominator of `Valid i` is certainly positive. -/
def validCertain (P : ℕ) (S : InputsBalls) (C : IntervalBalls) : Bool :=
  GridBall.posCertain (weightDenominatorBalls P S C).lo && GridBall.posCertain (S.kernel P).lo &&
    GridBall.posCertain S.x.lo && GridBall.posCertain (S.gap P).lo &&
    GridBall.posCertain (factorBalls P S C).neg.lo && GridBall.posCertain (S.x.powNat P 4).lo &&
    GridBall.posCertain ((S.x.sub (const P 10)).powNat P 2).lo &&
    GridBall.posCertain ((S.x.add (const P 10)).powNat P 2).lo &&
    GridBall.posCertain (weightBalls P S C).lo

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {C D : IntervalBalls} {i : Fin 8000} {χ' : RationalInterval}

private theorem factorBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) :
    (factorBalls P S C).Encloses P (factor i) :=
  sub_encloses h.2.1 (mul_encloses (add_encloses (InputsBalls.slopeFactor_encloses h false)
    (mul_encloses hC (sub_encloses (InputsBalls.slopeFactor_encloses h true)
      (InputsBalls.slopeFactor_encloses h false)))) h.2.2.1)

private theorem factorDerivativeBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) (hD : D.Encloses P χ') :
    (factorDerivativeBalls P S C D).Encloses P (factorDerivative i χ') :=
  add_encloses (mul_encloses hD (mul_encloses (sub_encloses
    (InputsBalls.slopeFactor_encloses h false) (InputsBalls.slopeFactor_encloses h true))
      h.2.2.1))
    (add_encloses (InputsBalls.factorDerivative_encloses h false) (mul_encloses hC
      (sub_encloses (InputsBalls.factorDerivative_encloses h true)
        (InputsBalls.factorDerivative_encloses h false))))

private theorem weightDenominatorBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) :
    (weightDenominatorBalls P S C).Encloses P (weightDenominator i) :=
  mul_encloses (mul_encloses (powNat_encloses h.1 3) (InputsBalls.gap_encloses h))
    (neg_encloses (factorBalls_encloses h hC))

/-- `weightBalls P S C` encloses `weight i` when `S` encloses `inputs i` and `C` encloses
`Cutoff.panelRange i`. -/
theorem weightBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) :
    (weightBalls P S C).Encloses P (weight i) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (InputsBalls.kernel_encloses h)
    (weightDenominatorBalls_encloses h hC))

private theorem logarithmBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) (hD : D.Encloses P χ') :
    (logarithmBalls P S C D).Encloses P (logarithm i χ') :=
  dyadicHull_encloses (add_encloses (add_encloses (sub_encloses
    (divPositiveOrZero_encloses (InputsBalls.kernelDerivative_encloses h)
      (InputsBalls.kernel_encloses h))
    (divPositiveOrZero_encloses (const_encloses 3) h.1))
    (divPositiveOrZero_encloses (constMul_encloses h.1 2) (InputsBalls.gap_encloses h)))
    (divPositiveOrZero_encloses (factorDerivativeBalls_encloses h hC hD)
      (neg_encloses (factorBalls_encloses h hC))))

private theorem dampingBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) (hD : D.Encloses P χ') :
    (dampingBalls P S C D).Encloses P (damping i χ') :=
  dyadicHull_encloses (add_encloses (constMul_encloses (add_encloses h.2.2.2.2.2.2
    h.2.2.2.2.2.1) _)
    (mul_encloses (constMul_encloses (add_encloses (mul_encloses h.2.2.2.2.2.2 h.1)
      h.2.2.2.2.1) _) (logarithmBalls_encloses h hC hD)))

private theorem multiplierTermBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) :
    (multiplierTermBalls P S C).Encloses P (multiplierTerm i) :=
  add_encloses
    (constMul_encloses (sqAny_encloses (mul_encloses (mul_encloses (powNat_encloses h.1 3)
      h.2.2.1) hC)) _)
    (constMul_encloses (sqAny_encloses (mul_encloses (mul_encloses
      (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h.2.2.1)
      (sub_encloses (const_encloses 1) hC))) _)

private theorem interactionBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) :
    (interactionBalls P S C).Encloses P (interaction i) :=
  dyadicHull_encloses (add_encloses (divPositiveOrZero_encloses
    (InputsBalls.kernelTerms_encloses h) (weightBalls_encloses h hC))
    (mul_encloses (multiplierTermBalls_encloses h hC) (weightBalls_encloses h hC)))

/-- `reserveBalls P S C D` encloses `reserve i χ'` when `S` encloses `inputs i`, `C` encloses
`Cutoff.panelRange i` and `D` encloses `χ'`. -/
theorem reserveBalls_encloses (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) (hD : D.Encloses P χ') :
    (reserveBalls P S C D).Encloses P (reserve i χ') :=
  dyadicHull_encloses (sub_encloses (sub_encloses (neg_encloses (dampingBalls_encloses h hC hD))
    (interactionBalls_encloses h hC)) (const_encloses _))

/-- When `S` encloses `inputs i` and `C` encloses `Cutoff.panelRange i`, a true
`validCertain P S C` proves `Valid i`. -/
theorem valid_of_validCertain (h : S.Encloses P (inputs i))
    (hC : C.Encloses P (Cutoff.panelRange i.val)) (hv : validCertain P S C = true) : Valid i := by
  simp only [validCertain, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := hv
  exact ⟨lo_pos_of (weightDenominatorBalls_encloses h hC) h₁,
    lo_pos_of (InputsBalls.kernel_encloses h) h₂, lo_pos_of h.1 h₃,
    lo_pos_of (InputsBalls.gap_encloses h) h₄,
    lo_pos_of (neg_encloses (factorBalls_encloses h hC)) h₅,
    lo_pos_of (powNat_encloses h.1 4) h₆,
    lo_pos_of (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h₇,
    lo_pos_of (powNat_encloses (add_encloses h.1 (const_encloses 10)) 2) h₈,
    lo_pos_of (weightBalls_encloses h hC) h₉⟩

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
