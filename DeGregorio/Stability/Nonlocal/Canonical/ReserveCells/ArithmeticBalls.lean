/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Arithmetic
public import CAS.Numerics.IntervalBalls
import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls

/-!
# Balls for the reserve evaluation where the cutoff is constant

`InputsBalls` holds balls for the seven input intervals of `Inputs`, and the definitions of
`Inputs` (`factor`, `weight`, `logarithm`, `damping`, `interaction`, `reserve`) have mirrors on
balls at precision `P` with the same expressions. Each mirror encloses its exact interval when
the input balls enclose the inputs (`InputsBalls.reserve_encloses` and its neighbours), and
`InputsBalls.validCertain` decides the positive denominators of `Inputs.Valid`
(`InputsBalls.valid_of_validCertain`).
-/

@[expose] public section

open CAS.Numerics IntervalBalls CAS.Continuum

namespace DeGregorio.Stability.Nonlocal.Canonical.ReserveCells

open DeGregorio.Profiles.NonlinearWeightBounds (cond_encloses)

/-- Balls for the seven input intervals of a cell. -/
structure InputsBalls where
  /-- Spatial coordinate. -/
  x : IntervalBalls
  /-- Profile value. -/
  f : IntervalBalls
  /-- First profile derivative. -/
  p : IntervalBalls
  /-- Second profile derivative. -/
  q : IntervalBalls
  /-- Velocity. -/
  u : IntervalBalls
  /-- First velocity derivative. -/
  v : IntervalBalls
  /-- Common normalization coefficient. -/
  c : IntervalBalls

namespace InputsBalls

/-- Each ball encloses its input interval at precision `P`. -/
def Encloses (P : ℕ) (S : InputsBalls) (s : Inputs) : Prop :=
  S.x.Encloses P s.x ∧ S.f.Encloses P s.f ∧ S.p.Encloses P s.p ∧ S.q.Encloses P s.q ∧
    S.u.Encloses P s.u ∧ S.v.Encloses P s.v ∧ S.c.Encloses P s.c

/-- The balls of `Inputs.slopeFactor`. -/
def slopeFactor (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  cond origin (constMul (1 / 5) S.x) (constMul (1 / 3) (S.x.sub (const P 10)))

/-- The balls of `Inputs.factor`. -/
def factor (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  S.f.sub ((S.slopeFactor P origin).mul P S.p)

/-- The balls of `Inputs.factorDerivative`. -/
def factorDerivative (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  (constMul (if origin then 4 / 5 else 2 / 3) S.p).sub ((S.slopeFactor P origin).mul P S.q)

/-- The balls of `Inputs.kernel`. -/
def kernel (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  ((const P 100).sub (constMul (1 / 2) (S.x.powNat P 2))).add
    (constMul (3 / 1000) (S.x.powNat P 4))

/-- The balls of `Inputs.kernelDerivative`. -/
def kernelDerivative (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  S.x.neg.add (constMul (3 / 250) (S.x.powNat P 3))

/-- The balls of `Inputs.gap`. -/
def gap (P : ℕ) (S : InputsBalls) : IntervalBalls := (const P 100).sub (S.x.powNat P 2)

/-- The balls of `Inputs.weightDenominator`. -/
def weightDenominator (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  ((S.x.powNat P 3).mul P (S.gap P)).mul P (S.factor P origin).neg

/-- The balls of `Inputs.weight`. -/
def weight (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  divPositiveOrZero P (S.kernel P) (S.weightDenominator P origin)

/-- The balls of `Inputs.logarithm`. -/
def logarithm (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  (((divPositiveOrZero P (S.kernelDerivative P) (S.kernel P)).sub
    (divPositiveOrZero P (const P 3) S.x)).add
    (divPositiveOrZero P (constMul 2 S.x) (S.gap P))).add
      (divPositiveOrZero P (S.factorDerivative P origin) (S.factor P origin).neg)

/-- The balls of `Inputs.damping`. -/
def damping (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  (constMul (3 / 2) (S.c.add S.v)).add
    ((constMul (1 / 2) ((S.c.mul P S.x).add S.u)).mul P (S.logarithm P origin))

/-- The balls of `Inputs.kernelTerms`. -/
def kernelTerms (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  ((divPositiveOrZero P (const P (1 / 6)) (S.x.powNat P 4)).add
    (divPositiveOrZero P (const P (7 / 1250)) ((S.x.sub (const P 10)).powNat P 2))).add
      (divPositiveOrZero P (const P (7 / 1250)) ((S.x.add (const P 10)).powNat P 2))

/-- The balls of `Inputs.multiplierTerm`. -/
def multiplierTerm (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  cond origin (constMul (3 / 50) (((S.x.powNat P 3).mul P S.p).powNat P 2))
    (constMul (625 / 126) ((((S.x.sub (const P 10)).powNat P 2).mul P S.p).powNat P 2))

/-- The balls of `Inputs.interaction`. -/
def interaction (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  (divPositiveOrZero P (S.kernelTerms P) (S.weight P origin)).add
    ((S.multiplierTerm P origin).mul P (S.weight P origin))

/-- The balls of `Inputs.reserve`. -/
def reserve (P : ℕ) (S : InputsBalls) (origin : Bool) : IntervalBalls :=
  (((S.damping P origin).neg.sub (S.interaction P origin)).sub (const P (3 / 10)))

/-- Every denominator of `Inputs.Valid` is certainly positive. -/
def validCertain (P : ℕ) (S : InputsBalls) (origin : Bool) : Bool :=
  GridBall.posCertain (S.weightDenominator P origin).lo && GridBall.posCertain (S.kernel P).lo &&
    GridBall.posCertain S.x.lo && GridBall.posCertain (S.gap P).lo &&
    GridBall.posCertain (S.factor P origin).neg.lo && GridBall.posCertain (S.x.powNat P 4).lo &&
    GridBall.posCertain ((S.x.sub (const P 10)).powNat P 2).lo &&
    GridBall.posCertain ((S.x.add (const P 10)).powNat P 2).lo &&
    GridBall.posCertain (S.weight P origin).lo

/-! ### Enclosures -/

variable {P : ℕ} {S : InputsBalls} {s : Inputs}

/-- `S.slopeFactor P origin` encloses `s.slopeFactor origin` when `S` encloses `s`. -/
theorem slopeFactor_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.slopeFactor P origin).Encloses P (s.slopeFactor origin) :=
  cond_encloses (constMul_encloses h.1 (1 / 5))
    (constMul_encloses (sub_encloses h.1 (const_encloses 10)) (1 / 3))

private theorem factor_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.factor P origin).Encloses P (s.factor origin) :=
  sub_encloses h.2.1 (mul_encloses (slopeFactor_encloses h origin) h.2.2.1)

/-- `S.factorDerivative P origin` encloses `s.factorDerivative origin` when `S` encloses `s`. -/
theorem factorDerivative_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.factorDerivative P origin).Encloses P (s.factorDerivative origin) :=
  sub_encloses (constMul_encloses h.2.2.1 _)
    (mul_encloses (slopeFactor_encloses h origin) h.2.2.2.1)

/-- `S.kernel P` encloses `s.kernel` when `S` encloses `s`. -/
theorem kernel_encloses (h : S.Encloses P s) : (S.kernel P).Encloses P s.kernel :=
  add_encloses (sub_encloses (const_encloses 100) (constMul_encloses (powNat_encloses h.1 2) _))
    (constMul_encloses (powNat_encloses h.1 4) _)

/-- `S.kernelDerivative P` encloses `s.kernelDerivative` when `S` encloses `s`. -/
theorem kernelDerivative_encloses (h : S.Encloses P s) :
    (S.kernelDerivative P).Encloses P s.kernelDerivative :=
  add_encloses (neg_encloses h.1) (constMul_encloses (powNat_encloses h.1 3) _)

/-- `S.gap P` encloses `s.gap` when `S` encloses `s`. -/
theorem gap_encloses (h : S.Encloses P s) : (S.gap P).Encloses P s.gap :=
  sub_encloses (const_encloses 100) (powNat_encloses h.1 2)

private theorem weightDenominator_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.weightDenominator P origin).Encloses P (s.weightDenominator origin) :=
  mul_encloses (mul_encloses (powNat_encloses h.1 3) (gap_encloses h))
    (neg_encloses (factor_encloses h origin))

private theorem weight_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.weight P origin).Encloses P (s.weight origin) :=
  divPositiveOrZero_encloses (kernel_encloses h) (weightDenominator_encloses h origin)

private theorem logarithm_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.logarithm P origin).Encloses P (s.logarithm origin) :=
  add_encloses (add_encloses (sub_encloses
    (divPositiveOrZero_encloses (kernelDerivative_encloses h) (kernel_encloses h))
    (divPositiveOrZero_encloses (const_encloses 3) h.1))
    (divPositiveOrZero_encloses (constMul_encloses h.1 2) (gap_encloses h)))
    (divPositiveOrZero_encloses (factorDerivative_encloses h origin)
      (neg_encloses (factor_encloses h origin)))

private theorem damping_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.damping P origin).Encloses P (s.damping origin) :=
  add_encloses (constMul_encloses (add_encloses h.2.2.2.2.2.2 h.2.2.2.2.2.1) _)
    (mul_encloses (constMul_encloses (add_encloses (mul_encloses h.2.2.2.2.2.2 h.1)
      h.2.2.2.2.1) _) (logarithm_encloses h origin))

/-- `S.kernelTerms P` encloses `s.kernelTerms` when `S` encloses `s`. -/
theorem kernelTerms_encloses (h : S.Encloses P s) : (S.kernelTerms P).Encloses P s.kernelTerms :=
  add_encloses (add_encloses
    (divPositiveOrZero_encloses (const_encloses _) (powNat_encloses h.1 4))
    (divPositiveOrZero_encloses (const_encloses _)
      (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2)))
    (divPositiveOrZero_encloses (const_encloses _)
      (powNat_encloses (add_encloses h.1 (const_encloses 10)) 2))

private theorem multiplierTerm_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.multiplierTerm P origin).Encloses P (s.multiplierTerm origin) :=
  cond_encloses
    (constMul_encloses (powNat_encloses (mul_encloses (powNat_encloses h.1 3) h.2.2.1) 2) _)
    (constMul_encloses (powNat_encloses (mul_encloses
      (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h.2.2.1) 2) _)

private theorem interaction_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.interaction P origin).Encloses P (s.interaction origin) :=
  add_encloses (divPositiveOrZero_encloses (kernelTerms_encloses h) (weight_encloses h origin))
    (mul_encloses (multiplierTerm_encloses h origin) (weight_encloses h origin))

/-- `S.reserve P origin` encloses `s.reserve origin` when `S` encloses `s`. -/
theorem reserve_encloses (h : S.Encloses P s) (origin : Bool) :
    (S.reserve P origin).Encloses P (s.reserve origin) :=
  sub_encloses (sub_encloses (neg_encloses (damping_encloses h origin))
    (interaction_encloses h origin)) (const_encloses _)

/-- When `S` encloses `s`, a true `S.validCertain P origin` proves `s.Valid origin`. -/
theorem valid_of_validCertain (h : S.Encloses P s) {origin : Bool}
    (hv : S.validCertain P origin = true) : s.Valid origin := by
  simp only [validCertain, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩ := hv
  exact ⟨lo_pos_of (weightDenominator_encloses h origin) h₁, lo_pos_of (kernel_encloses h) h₂,
    lo_pos_of h.1 h₃, lo_pos_of (gap_encloses h) h₄,
    lo_pos_of (neg_encloses (factor_encloses h origin)) h₅,
    lo_pos_of (powNat_encloses h.1 4) h₆,
    lo_pos_of (powNat_encloses (sub_encloses h.1 (const_encloses 10)) 2) h₇,
    lo_pos_of (powNat_encloses (add_encloses h.1 (const_encloses 10)) 2) h₈,
    lo_pos_of (weight_encloses h origin) h₉⟩

end InputsBalls

end DeGregorio.Stability.Nonlocal.Canonical.ReserveCells
