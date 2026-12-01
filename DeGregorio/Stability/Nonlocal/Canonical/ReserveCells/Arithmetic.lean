/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Continuum.Interval.Rational.Arithmetic

/-!
# Rational reserve evaluation where the cutoff is constant

Every reciprocal is accompanied by a positive-denominator check. The fallback
value merely keeps the evaluator total; the soundness theorem requires all
checks and cannot use that branch. Keeping the two constant-cutoff regions
separate avoids the dependence loss of enclosing both cutoffs independently.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

local notation "C" => RationalInterval.const

/-- Input ranges for the profile, velocity, and common normalization on a cell. -/
structure Inputs where
  /-- Spatial coordinate. -/
  x : RationalInterval
  /-- Profile value. -/
  f : RationalInterval
  /-- First profile derivative. -/
  p : RationalInterval
  /-- Second profile derivative. -/
  q : RationalInterval
  /-- Velocity. -/
  u : RationalInterval
  /-- First velocity derivative. -/
  v : RationalInterval
  /-- Common normalization coefficient. -/
  c : RationalInterval

namespace Inputs

/-- The coefficient of the first profile derivative in the selected factor. -/
def slopeFactor (s : Inputs) (origin : Bool) : RationalInterval :=
  if origin then (C (1 / 5)).mul s.x
  else (C (1 / 3)).mul (s.x.sub (C 10))

/-- The selected profile factor, whose negative is a weight denominator. -/
def factor (s : Inputs) (origin : Bool) : RationalInterval :=
  s.f.sub ((s.slopeFactor origin).mul s.p)

/-- Derivative of the selected factor on a constant-cutoff region. -/
def factorDerivative (s : Inputs) (origin : Bool) : RationalInterval :=
  ((C (if origin then 4 / 5 else 2 / 3)).mul s.p).sub
    ((s.slopeFactor origin).mul s.q)

/-- The numerator of the canonical weight. -/
def kernel (s : Inputs) : RationalInterval :=
  ((C 100).sub ((C (1 / 2)).mul (s.x.powNat 2))).add
    ((C (3 / 1000)).mul (s.x.powNat 4))

/-- Derivative of the weight numerator. -/
def kernelDerivative (s : Inputs) : RationalInterval :=
  s.x.neg.add ((C (3 / 250)).mul (s.x.powNat 3))

/-- The squared distance factor from the two support endpoints. -/
def gap (s : Inputs) : RationalInterval := (C 100).sub (s.x.powNat 2)

/-- Positive denominator in the canonical weight formula. -/
def weightDenominator (s : Inputs) (origin : Bool) : RationalInterval :=
  ((s.x.powNat 3).mul s.gap).mul (s.factor origin).neg

/-- Enclosure of the canonical weight. -/
def weight (s : Inputs) (origin : Bool) : RationalInterval :=
  divPositiveOrZero s.kernel (s.weightDenominator origin)

/-- Enclosure of the logarithmic weight derivative. -/
def logarithm (s : Inputs) (origin : Bool) : RationalInterval :=
  (((divPositiveOrZero s.kernelDerivative s.kernel).sub (divPositiveOrZero (C 3) s.x)).add
    (divPositiveOrZero ((C 2).mul s.x) s.gap)).add
      (divPositiveOrZero (s.factorDerivative origin) (s.factor origin).neg)

/-- Enclosure of the damping coefficient, retaining the signed transport. -/
def damping (s : Inputs) (origin : Bool) : RationalInterval :=
  ((C (3 / 2)).mul (s.c.add s.v)).add
    (((C (1 / 2)).mul ((s.c.mul s.x).add s.u)).mul (s.logarithm origin))

/-- The three singular kernels in the interaction coefficient. -/
def kernelTerms (s : Inputs) : RationalInterval :=
  ((divPositiveOrZero (C (1 / 6)) (s.x.powNat 4)).add
    (divPositiveOrZero (C (7 / 1250)) ((s.x.sub (C 10)).powNat 2))).add
      (divPositiveOrZero (C (7 / 1250)) ((s.x.add (C 10)).powNat 2))

/-- Only one multiplier remains on each constant-cutoff region. -/
def multiplierTerm (s : Inputs) (origin : Bool) : RationalInterval :=
  if origin then
    (C (3 / 50)).mul (((s.x.powNat 3).mul s.p).powNat 2)
  else
    (C (625 / 126)).mul ((((s.x.sub (C 10)).powNat 2).mul s.p).powNat 2)

/-- The complete interaction coefficient on a constant-cutoff region. -/
def interaction (s : Inputs) (origin : Bool) : RationalInterval :=
  (divPositiveOrZero s.kernelTerms (s.weight origin)).add
    ((s.multiplierTerm origin).mul (s.weight origin))

/-- The reserve remaining after damping, interactions, and the fixed `3/10` loss. -/
def reserve (s : Inputs) (origin : Bool) : RationalInterval :=
  ((s.damping origin).neg.sub (s.interaction origin)).sub (C (3 / 10))

/-- All positive denominator checks used by this reserve evaluator. -/
def Valid (s : Inputs) (origin : Bool) : Prop :=
  0 < (s.weightDenominator origin).lo ∧
  0 < s.kernel.lo ∧
  0 < s.x.lo ∧
  0 < s.gap.lo ∧
  0 < (s.factor origin).neg.lo ∧
  0 < (s.x.powNat 4).lo ∧
  0 < ((s.x.sub (C 10)).powNat 2).lo ∧
  0 < ((s.x.add (C 10)).powNat 2).lo ∧
  0 < (s.weight origin).lo

instance (s : Inputs) (origin : Bool) : Decidable (s.Valid origin) := by
  unfold Valid
  infer_instance

end Inputs

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
