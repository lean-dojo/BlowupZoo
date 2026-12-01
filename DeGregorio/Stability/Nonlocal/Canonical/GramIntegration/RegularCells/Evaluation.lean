/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Table
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCells
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Evaluation
public import CAS.Continuum.Interval.Rational.DyadicHull

/-!
# Signed weight and reserve ranges on closed paper panels

The cutoff ranges retain their signs and their variation on each panel. Rounding
outward after each substantial quotient keeps exact rational replay small; it
adds less than one part in `2^40` at each endpoint. The derivative range is an
explicit input, so the same soundness proof accepts the refined cutoff table.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open ReserveCells

local notation "C" => RationalInterval.const

/-- A common dyadic denominator for the intermediate ranges. -/
def compact (I : RationalInterval) : RationalInterval := I.dyadicHull 40

/-- Outward rounding keeps every real value in the original interval. -/
theorem compact_sound {I : RationalInterval} {x : ℝ} (hx : I.MemReal x) :
    (compact I).MemReal x := dyadicHull_sound 40 hx

/-- The affine profile factor preserves the common cutoff dependence. -/
def factor (i : Fin 8000) : RationalInterval :=
  let s := inputs i
  s.f.sub (((s.slopeFactor false).add
    ((Cutoff.panelRange i.val).mul ((s.slopeFactor true).sub (s.slopeFactor false)))).mul s.p)

/-- Signed differentiation of the profile combination, including the moving cutoff. -/
def factorDerivative (i : Fin 8000) (χ' : RationalInterval) : RationalInterval :=
  let s := inputs i
  (χ'.mul (((s.slopeFactor false).sub (s.slopeFactor true)).mul s.p)).add
    ((s.factorDerivative false).add
      ((Cutoff.panelRange i.val).mul
        ((s.factorDerivative true).sub (s.factorDerivative false))))

/-- The denominator in the canonical positive-weight formula. -/
def weightDenominator (i : Fin 8000) : RationalInterval :=
  (((inputs i).x.powNat 3).mul (inputs i).gap).mul (factor i).neg

/-- A compact enclosure of the canonical weight. -/
def weight (i : Fin 8000) : RationalInterval :=
  compact (divPositiveOrZero (inputs i).kernel (weightDenominator i))

/-- The logarithmic derivative is evaluated before multiplying by transport. -/
def logarithm (i : Fin 8000) (χ' : RationalInterval) : RationalInterval :=
  let s := inputs i
  compact ((((divPositiveOrZero s.kernelDerivative s.kernel).sub (divPositiveOrZero (C 3) s.x)).add
    (divPositiveOrZero ((C 2).mul s.x) s.gap)).add
      (divPositiveOrZero (factorDerivative i χ') (factor i).neg))

/-- Damping with its signed transport coefficient. -/
def damping (i : Fin 8000) (χ' : RationalInterval) : RationalInterval :=
  let s := inputs i
  compact (((C (3 / 2)).mul (s.c.add s.v)).add
    (((C (1 / 2)).mul ((s.c.mul s.x).add s.u)).mul (logarithm i χ')))

/-- Both cutoff multipliers are retained on transition panels. -/
def multiplierTerm (i : Fin 8000) : RationalInterval :=
  let s := inputs i
  let χ := Cutoff.panelRange i.val
  ((C (3 / 50)).mul ((((s.x.powNat 3).mul s.p).mul χ).powNat 2)).add
    ((C (625 / 126)).mul
      (((((s.x.sub (C 10)).powNat 2).mul s.p).mul ((C 1).sub χ)).powNat 2))

/-- All kernel and multiplier contributions to the interaction coefficient. -/
def interaction (i : Fin 8000) : RationalInterval :=
  compact ((divPositiveOrZero (inputs i).kernelTerms (weight i)).add
    ((multiplierTerm i).mul (weight i)))

/-- The reserve after subtracting the paper's fixed `3/10` loss. -/
def reserve (i : Fin 8000) (χ' : RationalInterval) : RationalInterval :=
  compact (((damping i χ').neg.sub (interaction i)).sub (C (3 / 10)))

/-- Exactly the denominator checks needed for the weight and reserve evaluation. -/
def Valid (i : Fin 8000) : Prop :=
  0 < (weightDenominator i).lo ∧
  0 < (inputs i).kernel.lo ∧
  0 < (inputs i).x.lo ∧
  0 < (inputs i).gap.lo ∧
  0 < (factor i).neg.lo ∧
  0 < ((inputs i).x.powNat 4).lo ∧
  0 < (((inputs i).x.sub (C 10)).powNat 2).lo ∧
  0 < (((inputs i).x.add (C 10)).powNat 2).lo ∧
  0 < (weight i).lo

instance (i : Fin 8000) : Decidable (Valid i) := by
  unfold Valid
  infer_instance

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
