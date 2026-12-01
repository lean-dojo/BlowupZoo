/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Inputs

/-!
# Rational reserve evaluation across the cutoff transition

The cutoff value lies between linear envelopes based at four and six. Its
derivative has a rational majorant that vanishes at both joins. Keeping the
two profile factors as one affine expression in the cutoff preserves enough
dependence to certify the transition without evaluating exponentials per cell.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition

local notation "C" => RationalInterval.const

/-- Linear cutoff envelopes, made total outside the transition as well. -/
def cutoff (s : Inputs) : RationalInterval :=
  let lo := max 0 (1 - (4 / 5) * (s.x.hi - 4))
  let hi := min 1 ((4 / 5) * (6 - s.x.lo))
  ⟨⟨lo, max lo hi⟩, le_max_left _ _⟩

/-- The desingularizing coordinate `(x-4)(6-x)`. -/
def transitionCoordinate (s : Inputs) : RationalInterval :=
  (s.x.sub (C 4)).mul ((C 6).sub s.x)

/-- Polynomial numerator of the cutoff derivative majorant. -/
def cutoffNumerator (s : Inputs) : RationalInterval :=
  ((C 12).mul ((C 4).sub ((C 2).mul (transitionCoordinate s)))).mul
    ((transitionCoordinate s).powNat 2)

/-- Polynomial denominator of the cutoff derivative majorant. -/
def cutoffDenominator (s : Inputs) : RationalInterval :=
  (((C 48).mul ((transitionCoordinate s).powNat 4)).add
    (((C 48).mul ((C 1).sub (transitionCoordinate s))).mul
      ((transitionCoordinate s).powNat 2))).add
    ((C 16).mul (((C 1).sub (transitionCoordinate s)).powNat 2))

/-- The smaller of the global and rational derivative bounds. -/
def cutoffDerivativeCap (s : Inputs) : ℚ :=
  max 0 (min (4 / 5) (divPositiveOrZero (cutoffNumerator s) (cutoffDenominator s)).hi)

/-- Monotonicity fixes the derivative's sign. -/
def cutoffDerivative (s : Inputs) : RationalInterval :=
  ⟨⟨-cutoffDerivativeCap s, 0⟩, neg_nonpos.mpr (le_max_left _ _)⟩

/-- The profile combination retains its affine dependence on the cutoff. -/
def factor (s : Inputs) : RationalInterval :=
  s.f.sub (((s.slopeFactor false).add
    ((cutoff s).mul ((s.slopeFactor true).sub (s.slopeFactor false)))).mul s.p)

/-- The derivative includes the signed contribution from the moving cutoff. -/
def factorDerivative (s : Inputs) : RationalInterval :=
  ((cutoffDerivative s).mul
    (((s.slopeFactor false).sub (s.slopeFactor true)).mul s.p)).add
    ((s.factorDerivative false).add
      ((cutoff s).mul ((s.factorDerivative true).sub (s.factorDerivative false))))

/-- The canonical positive weight denominator. -/
def weightDenominator (s : Inputs) : RationalInterval :=
  ((s.x.powNat 3).mul s.gap).mul (factor s).neg

/-- Enclosure of the canonical weight. -/
def weight (s : Inputs) : RationalInterval :=
  divPositiveOrZero s.kernel (weightDenominator s)

/-- The logarithmic derivative avoids differentiating interval expressions. -/
def logarithm (s : Inputs) : RationalInterval :=
  (((divPositiveOrZero s.kernelDerivative s.kernel).sub (divPositiveOrZero (C 3) s.x)).add
    (divPositiveOrZero ((C 2).mul s.x) s.gap)).add
      (divPositiveOrZero (factorDerivative s) (factor s).neg)

/-- Damping with the signed normalized transport. -/
def damping (s : Inputs) : RationalInterval :=
  ((C (3 / 2)).mul (s.c.add s.v)).add
    (((C (1 / 2)).mul ((s.c.mul s.x).add s.u)).mul (logarithm s))

/-- Both cutoff multipliers contribute in the transition. -/
def multiplierTerm (s : Inputs) : RationalInterval :=
  ((C (3 / 50)).mul ((((s.x.powNat 3).mul s.p).mul (cutoff s)).powNat 2)).add
    ((C (625 / 126)).mul
      (((((s.x.sub (C 10)).powNat 2).mul s.p).mul ((C 1).sub (cutoff s))).powNat 2))

/-- All three kernels and both multipliers of the interaction coefficient. -/
def interaction (s : Inputs) : RationalInterval :=
  (divPositiveOrZero s.kernelTerms (weight s)).add ((multiplierTerm s).mul (weight s))

/-- The reserve after the fixed `3/10` loss. -/
def reserve (s : Inputs) : RationalInterval :=
  ((damping s).neg.sub (interaction s)).sub (C (3 / 10))

/-- The positive denominator checks required by the transition evaluator. -/
def Valid (s : Inputs) : Prop :=
  0 < (cutoffDenominator s).lo ∧
  0 < (weightDenominator s).lo ∧
  0 < s.kernel.lo ∧
  0 < s.x.lo ∧
  0 < s.gap.lo ∧
  0 < (factor s).neg.lo ∧
  0 < (s.x.powNat 4).lo ∧
  0 < ((s.x.sub (C 10)).powNat 2).lo ∧
  0 < ((s.x.add (C 10)).powNat 2).lo ∧
  0 < (weight s).lo

instance (s : Inputs) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition
