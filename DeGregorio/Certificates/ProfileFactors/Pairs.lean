/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Integers
public import DeGregorio.Certificates.SlopeResidual.Pairs

/-!
# Hermite factor controls on pairs of natural numbers

The cleared Bernstein control `hermiteFactorNumerator n q t a b da db E k` is a base part,
linear in the nodal and slope numerators, plus the error numerator `E` times the radius
`|L k| + |R k|` of the two slope coefficients. `hermiteFactorPairs n q t a b da db` computes
the four base parts on pairs of natural numbers and the four radii as natural numbers, sharing
their common factors, and `FactorPairs.withError F E k` adds the error term
(`pairValue_withError`).

On panel `i` of the profile data, `factorPair q center i E k` reads the stored value and slope
numerators as biased slots and takes `t = i - center` (`pairValue_factorPair`); the error
numerator `residualBudget` gives the upper controls and its negative the lower controls. The
certificates of both weight factors then compare natural numbers only.
-/

@[expose] public section

namespace DeGregorio.Profiles.FactorCertificate

open GlobalReplay CAS.Splines CAS.Numerics

/-- The four base controls of one factor on one panel as pairs, and their error radii. -/
structure FactorPairs where
  /-- Base part of control `0`. -/
  base₀ : ℕ × ℕ
  /-- Base part of control `1`. -/
  base₁ : ℕ × ℕ
  /-- Base part of control `2`. -/
  base₂ : ℕ × ℕ
  /-- Base part of control `3`. -/
  base₃ : ℕ × ℕ
  /-- Error radius of control `0`. -/
  radius₀ : ℕ
  /-- Error radius of control `1`. -/
  radius₁ : ℕ
  /-- Error radius of control `2`. -/
  radius₂ : ℕ
  /-- Error radius of control `3`. -/
  radius₃ : ℕ

/-- Base part of control `k`. -/
def FactorPairs.base (F : FactorPairs) (k : ℕ) : ℕ × ℕ :=
  cond (Nat.beq k 0) F.base₀ (cond (Nat.beq k 1) F.base₁ (cond (Nat.beq k 2) F.base₂ F.base₃))

/-- Error radius of control `k`. -/
def FactorPairs.radius (F : FactorPairs) (k : ℕ) : ℕ :=
  cond (Nat.beq k 0) F.radius₀
    (cond (Nat.beq k 1) F.radius₁ (cond (Nat.beq k 2) F.radius₂ F.radius₃))

/-- Control `k` with the signed error numerator `E`. -/
def FactorPairs.withError (F : FactorPairs) (E : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  pairAdd (F.base k) (pairSmul (F.radius k) E)

/-- The base parts and radii of the controls of `hermiteFactorNumerator n q t a b da db`. -/
def hermiteFactorPairs (n q : ℕ) (t a b da db : ℕ × ℕ) : FactorPairs :=
  let s := pairSub b a
  let t₁ := pairAdd t (pairOfNat 1)
  let A := pairSmul (3 * n * q) a
  let B := pairSmul (3 * n * q) b
  let l₀ := pairSmul 3 (pairNeg t)
  let l₁ := pairSub (pairAdd (pairOfNat q) t) (pairOfNat 1)
  let l₂ := pairSmul 2 t₁
  let r₁ := pairSmul 2 t
  let r₂ := pairAdd (pairSub t (pairOfNat q)) (pairOfNat 2)
  let r₃ := pairSmul 3 (pairNeg t₁)
  ⟨pairAdd A (pairMul l₀ da),
    pairAdd (pairAdd (pairSub A (pairSmul (6 * n) (pairMul t s))) (pairMul l₁ da))
      (pairMul r₁ db),
    pairAdd (pairAdd (pairSub B (pairSmul (6 * n) (pairMul t₁ s))) (pairMul l₂ da))
      (pairMul r₂ db),
    pairAdd B (pairMul r₃ db),
    pairAbs l₀, Nat.add (pairAbs l₁) (pairAbs r₁), Nat.add (pairAbs l₂) (pairAbs r₂), pairAbs r₃⟩

private theorem hermiteFactorNumerator_zero (n q t a b da db E : ℤ) :
    hermiteFactorNumerator n q t a b da db E 0 =
      3 * n * q * a + -3 * t * da + 0 * db + (|-3 * t| + |0|) * E := rfl

private theorem hermiteFactorNumerator_one (n q t a b da db E : ℤ) :
    hermiteFactorNumerator n q t a b da db E 1 =
      (3 * n * q * a - 6 * n * t * (b - a)) + (q - 1 + t) * da + 2 * t * db +
        (|q - 1 + t| + |2 * t|) * E := rfl

private theorem hermiteFactorNumerator_two (n q t a b da db E : ℤ) :
    hermiteFactorNumerator n q t a b da db E 2 =
      (3 * n * q * b - 6 * n * (t + 1) * (b - a)) + 2 * (t + 1) * da + (t - q + 2) * db +
        (|2 * (t + 1)| + |t - q + 2|) * E := rfl

private theorem hermiteFactorNumerator_three (n q t a b da db E : ℤ) :
    hermiteFactorNumerator n q t a b da db E 3 =
      3 * n * q * b + 0 * da + -3 * (t + 1) * db + (|0| + |-3 * (t + 1)|) * E := rfl

section Values

variable (n q : ℕ) (t a b da db : ℕ × ℕ) (e : ℤ)

private theorem hermiteFactorPairs_zero :
    pairValue (hermiteFactorPairs n q t a b da db).base₀ +
        ((hermiteFactorPairs n q t a b da db).radius₀ : ℤ) * e =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) e 0 := by
  have hl : pairValue (pairSmul 3 (pairNeg t)) = -3 * pairValue t := by
    simp only [pairValue_pairSmul, pairValue_pairNeg]
    push_cast
    ring
  rw [hermiteFactorNumerator_zero]
  simp only [hermiteFactorPairs, cast_pairAbs]
  rw [hl]
  simp only [pairValue_pairAdd, pairValue_pairMul, pairValue_pairSmul, hl, abs_zero]
  push_cast
  ring

private theorem hermiteFactorPairs_one :
    pairValue (hermiteFactorPairs n q t a b da db).base₁ +
        ((hermiteFactorPairs n q t a b da db).radius₁ : ℤ) * e =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) e 1 := by
  have hl : pairValue (pairSub (pairAdd (pairOfNat q) t) (pairOfNat 1)) = q - 1 + pairValue t := by
    simp only [pairValue_pairSub, pairValue_pairAdd, pairValue_pairOfNat]
    push_cast
    ring
  have hr : pairValue (pairSmul 2 t) = 2 * pairValue t := by
    simp only [pairValue_pairSmul]
    push_cast
    ring
  rw [hermiteFactorNumerator_one]
  simp only [hermiteFactorPairs, Nat.add_eq, Nat.cast_add, cast_pairAbs]
  rw [hl, hr]
  simp only [pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub, pairValue_pairSmul, hl, hr]
  push_cast
  ring

private theorem hermiteFactorPairs_two :
    pairValue (hermiteFactorPairs n q t a b da db).base₂ +
        ((hermiteFactorPairs n q t a b da db).radius₂ : ℤ) * e =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) e 2 := by
  have hl : pairValue (pairSmul 2 (pairAdd t (pairOfNat 1))) = 2 * (pairValue t + 1) := by
    simp only [pairValue_pairSmul, pairValue_pairAdd, pairValue_pairOfNat]
    push_cast
    ring
  have hr : pairValue (pairAdd (pairSub t (pairOfNat q)) (pairOfNat 2)) =
      pairValue t - q + 2 := by
    simp only [pairValue_pairSub, pairValue_pairAdd, pairValue_pairOfNat]
    push_cast
    ring
  rw [hermiteFactorNumerator_two]
  simp only [hermiteFactorPairs, Nat.add_eq, Nat.cast_add, cast_pairAbs]
  rw [hl, hr]
  simp only [pairValue_pairAdd, pairValue_pairMul, pairValue_pairSub, pairValue_pairSmul,
    pairValue_pairOfNat, hl, hr]
  push_cast
  ring

private theorem hermiteFactorPairs_three :
    pairValue (hermiteFactorPairs n q t a b da db).base₃ +
        ((hermiteFactorPairs n q t a b da db).radius₃ : ℤ) * e =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) e 3 := by
  have hr : pairValue (pairSmul 3 (pairNeg (pairAdd t (pairOfNat 1)))) =
      -3 * (pairValue t + 1) := by
    simp only [pairValue_pairSmul, pairValue_pairNeg, pairValue_pairAdd, pairValue_pairOfNat]
    push_cast
    ring
  rw [hermiteFactorNumerator_three]
  simp only [hermiteFactorPairs, cast_pairAbs]
  rw [hr]
  simp only [pairValue_pairAdd, pairValue_pairMul, pairValue_pairSmul, hr, abs_zero]
  push_cast
  ring

private theorem pairValue_base_add_radius (k : Fin 4) :
    pairValue ((hermiteFactorPairs n q t a b da db).base k.val) +
        ((hermiteFactorPairs n q t a b da db).radius k.val : ℤ) * e =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) e k := by
  fin_cases k
  exacts [hermiteFactorPairs_zero n q t a b da db e, hermiteFactorPairs_one n q t a b da db e,
    hermiteFactorPairs_two n q t a b da db e, hermiteFactorPairs_three n q t a b da db e]

private theorem pairValue_withError (E : ℕ × ℕ) (k : Fin 4) :
    pairValue ((hermiteFactorPairs n q t a b da db).withError E k.val) =
      hermiteFactorNumerator n q (pairValue t) (pairValue a) (pairValue b) (pairValue da)
        (pairValue db) (pairValue E) k := by
  rw [FactorPairs.withError, pairValue_pairAdd, pairValue_pairSmul, pairValue_base_add_radius]

end Values

/-- The base parts and radii of the factor with coefficient `1/q` and center `center/800` on
panel `i`, from the stored numerators. -/
def factorPairs (q center i : ℕ) : FactorPairs :=
  hermiteFactorPairs 800 q (i, center) (valuePair i) (valuePair (i + 1)) (slopePair i)
    (slopePair (i + 1))

/-- On a panel `i < 8000`, the base part of control `k` of `factorPairs q center i` plus `e` times
its radius is the Hermite factor numerator with error numerator `e`. -/
theorem factorPairs_base_add_radius (q center : ℕ) {i : ℕ} (hi : i < 8000) (k : Fin 4) (e : ℤ) :
    pairValue ((factorPairs q center i).base k.val) +
        ((factorPairs q center i).radius k.val : ℤ) * e =
      hermiteFactorNumerator 800 q ((i : ℤ) - center) (valueInteger i) (valueInteger (i + 1))
        (slopeInteger i) (slopeInteger (i + 1)) e k := by
  rw [factorPairs, pairValue_base_add_radius, pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001), pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001)]
  rfl

/-- Control `k` of the factor with coefficient `1/q` and center `center/800` on panel `i`, with
error numerator `E`, on pairs. -/
def factorPair (q center i : ℕ) (E : ℕ × ℕ) (k : ℕ) : ℕ × ℕ :=
  (factorPairs q center i).withError E k

/-- On a panel `i < 8000`, control `k` of `factorPair q center i E` has the value of the Hermite
factor numerator with error numerator `pairValue E`. -/
theorem pairValue_factorPair (q center : ℕ) {i : ℕ} (hi : i < 8000) (E : ℕ × ℕ) (k : Fin 4) :
    pairValue (factorPair q center i E k.val) =
      hermiteFactorNumerator 800 q ((i : ℤ) - center) (valueInteger i) (valueInteger (i + 1))
        (slopeInteger i) (slopeInteger (i + 1)) (pairValue E) k := by
  rw [factorPair, factorPairs, pairValue_withError, pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001), pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001)]
  rfl

/-- The upper control `k` of panel `i`, with the error numerator `residualBudget`. -/
def factorUpperPair (q center i k : ℕ) : ℕ × ℕ :=
  factorPair q center i (pairOfNat residualBudget) k

/-- For `i < 8000`, `factorUpperPair q center i k.val` has value
`integerFactorUpper q center i k`. -/
theorem pairValue_factorUpperPair (q center : ℕ) {i : ℕ} (hi : i < 8000) (k : Fin 4) :
    pairValue (factorUpperPair q center i k.val) = integerFactorUpper q center i k := by
  rw [factorUpperPair, pairValue_factorPair q center hi, pairValue_pairOfNat]
  rfl

end DeGregorio.Profiles.FactorCertificate
