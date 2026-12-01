/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Pairs
public import DeGregorio.Profiles.NonlinearWeightBounds.Profile

/-!
# Differential controls on pairs of natural numbers

The controls of `a p + b (x - c) p' + d (x - c)² p''` for a cubic
`p = A + P z + C z² + D z³` are `3 e₀`, `3 e₀ + e₁`, `3 e₀ + 2 e₁ + e₂` and
`3 (e₀ + e₁ + e₂ + e₃)`, where, with the shift `s`,
`e₀ = a A + b s P + 2 d s² C`, `e₁ = (a + b) P + (2 b + 4 d) s C + 6 d s² D`,
`e₂ = (a + 2 b + 2 d) C + (3 b + 12 d) s D` and `e₃ = (a + 3 b + 6 d) D`.
On a Hermite panel `C = 3 (B - A) - 2 P - Q` and `D = 2 (A - B) + P + Q`. The coefficients of
the slopes `P` and `Q` in control `k` are quadratics in `s` (in `s + 1` for `k = 3`) that do
not depend on the data, and the sums of the absolute values of their coefficients bound the
error radius of `differentialLower` (`slopeRadius_le_zero` to `slopeRadius_le_three`).

`lowerControls` evaluates the four controls on pairs of natural numbers, lowered by these
bounds, so its values are at most the integer lower controls (`pairValue_lowerControls_le`).
The panel data `hermitePairs i` and the products with the shift in `shiftedPairs` are shared by
every differential expression with the same center, the integer coefficients `a, b, d` enter
through `scalePair`, and `lowerNonneg` decides four signs by natural comparisons
(`lowerNonneg_spec`).
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open GlobalReplay CAS.Splines CAS.Numerics

/-- Control `0` of `cubicDifferentialControl a b d s A B C D` is `3 e₀`, where
`e₀ = a A + b s B + 2 d s² C`. -/
theorem cubicDifferentialControl_apply_zero {R : Type*} [CommRing R] (a b d s A B C D : R) :
    cubicDifferentialControl a b d s A B C D 0 =
      3 * (a * A + b * s * B + 2 * d * s ^ 2 * C) := rfl

/-- Control `1` of `cubicDifferentialControl a b d s A B C D` is `3 e₀ + e₁`, where `e₀` is as in
`cubicDifferentialControl_apply_zero` and `e₁ = (a + b) B + (2 b + 4 d) s C + 6 d s² D`. -/
theorem cubicDifferentialControl_apply_one {R : Type*} [CommRing R] (a b d s A B C D : R) :
    cubicDifferentialControl a b d s A B C D 1 =
      3 * (a * A + b * s * B + 2 * d * s ^ 2 * C) +
        ((a + b) * B + (2 * b + 4 * d) * s * C + 6 * d * s ^ 2 * D) := rfl

/-- Control `2` of `cubicDifferentialControl a b d s A B C D` is `3 e₀ + 2 e₁ + e₂`, where `e₀`
and `e₁` are as in `cubicDifferentialControl_apply_one` and
`e₂ = (a + 2 b + 2 d) C + (3 b + 12 d) s D`. -/
theorem cubicDifferentialControl_apply_two {R : Type*} [CommRing R] (a b d s A B C D : R) :
    cubicDifferentialControl a b d s A B C D 2 =
      3 * (a * A + b * s * B + 2 * d * s ^ 2 * C) +
        2 * ((a + b) * B + (2 * b + 4 * d) * s * C + 6 * d * s ^ 2 * D) +
        ((a + 2 * b + 2 * d) * C + (3 * b + 12 * d) * s * D) := rfl

/-- Control `3` of `cubicDifferentialControl a b d s A B C D` is `3 (e₀ + e₁ + e₂ + e₃)`, where
`e₀, e₁, e₂` are as in `cubicDifferentialControl_apply_two` and `e₃ = (a + 3 b + 6 d) D`. -/
theorem cubicDifferentialControl_apply_three {R : Type*} [CommRing R] (a b d s A B C D : R) :
    cubicDifferentialControl a b d s A B C D 3 =
      3 * ((a * A + b * s * B + 2 * d * s ^ 2 * C) +
        ((a + b) * B + (2 * b + 4 * d) * s * C + 6 * d * s ^ 2 * D) +
        ((a + 2 * b + 2 * d) * C + (3 * b + 12 * d) * s * D) + (a + 3 * b + 6 * d) * D) := rfl

/-- `differentialLower` with its shift and error radius written out. -/
theorem differentialLower_eq (a b d center : ℤ) (i : ℕ) (k : Fin 4) :
    differentialLower a b d center i k =
      hermiteDifferentialControl a b d ((i : ℤ) - center) (800 * valueInteger i)
          (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) k -
        (|hermiteDifferentialControl a b d ((i : ℤ) - center) 0 0 1 0 k| +
          |hermiteDifferentialControl a b d ((i : ℤ) - center) 0 0 0 1 k|) * residualBudget :=
  rfl

/-- The cubic data of a Hermite panel on pairs. -/
structure HermitePairs where
  /-- The scaled left value `A`. -/
  A : ℕ × ℕ
  /-- The left slope `P`. -/
  P : ℕ × ℕ
  /-- The coefficient `C = 3 (B - A) - 2 P - Q` of `z²`. -/
  C : ℕ × ℕ
  /-- The coefficient `D = 2 (A - B) + P + Q` of `z³`. -/
  D : ℕ × ℕ

/-- The cubic data of panel `i`, with `A = 800 vᵢ`, `B = 800 vᵢ₊₁`, `P = σᵢ` and `Q = σᵢ₊₁`
read from the stored numerators. -/
def hermitePairs (i : ℕ) : HermitePairs :=
  let A := pairSmul 800 (valuePair i)
  let B := pairSmul 800 (valuePair (i + 1))
  let P := slopePair i
  let Q := slopePair (i + 1)
  ⟨A, P, pairSub (pairSub (pairSmul 3 (pairSub B A)) (pairSmul 2 P)) Q,
    pairAdd (pairAdd (pairSmul 2 (pairSub A B)) P) Q⟩

private theorem pairValue_hermitePairs_A {i : ℕ} (hi : i < 8000) :
    pairValue (hermitePairs i).A = 800 * valueInteger i := by
  simp only [hermitePairs, pairValue_pairSmul, pairValue_valuePair (by omega : i < 8001),
    Nat.cast_ofNat]

private theorem pairValue_hermitePairs_P {i : ℕ} (hi : i < 8000) :
    pairValue (hermitePairs i).P = slopeInteger i := by
  simp only [hermitePairs, pairValue_slopePair (by omega : i < 8001)]

private theorem pairValue_hermitePairs_C {i : ℕ} (hi : i < 8000) :
    pairValue (hermitePairs i).C = 3 * (800 * valueInteger (i + 1) - 800 * valueInteger i) -
      2 * slopeInteger i - slopeInteger (i + 1) := by
  simp only [hermitePairs, pairValue_pairSub, pairValue_pairSmul,
    pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001),
    pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001), Nat.cast_ofNat]

private theorem pairValue_hermitePairs_D {i : ℕ} (hi : i < 8000) :
    pairValue (hermitePairs i).D = 2 * (800 * valueInteger i - 800 * valueInteger (i + 1)) +
      slopeInteger i + slopeInteger (i + 1) := by
  simp only [hermitePairs, pairValue_pairAdd, pairValue_pairSub, pairValue_pairSmul,
    pairValue_valuePair (by omega : i < 8001),
    pairValue_valuePair (by omega : i + 1 < 8001),
    pairValue_slopePair (by omega : i < 8001),
    pairValue_slopePair (by omega : i + 1 < 8001), Nat.cast_ofNat]

/-- The product `c x` for an integer `c`, by one natural multiplication per entry. -/
def scalePair (c : ℤ) (x : ℕ × ℕ) : ℕ × ℕ :=
  match c with
  | .ofNat m => (Nat.mul m x.1, Nat.mul m x.2)
  | .negSucc m => (Nat.mul (m + 1) x.2, Nat.mul (m + 1) x.1)

/-- The value of `scalePair c x` is `c` times the value of `x`. -/
@[simp] theorem pairValue_scalePair (c : ℤ) (x : ℕ × ℕ) :
    pairValue (scalePair c x) = c * pairValue x := by
  cases c with
  | ofNat m =>
    simp only [scalePair, pairValue, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_natCast]
    ring
  | negSucc m =>
    simp only [scalePair, pairValue, Nat.mul_eq, Nat.cast_mul, Int.negSucc_eq]
    push_cast
    ring

/-- The product `s x` for `s = ±σ`, the sign given by `neg`. -/
def shiftPair (neg : Bool) (σ : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  cond neg (Nat.mul σ x.2, Nat.mul σ x.1) (Nat.mul σ x.1, Nat.mul σ x.2)

/-- The shift `s = i - c` of panel `i` by its sign and size, and its products with the cubic
data of the panel. -/
structure ShiftedPairs where
  /-- Whether `s < 0`. -/
  neg : Bool
  /-- The size `|s|`. -/
  sa : ℕ
  /-- The square `s²`. -/
  sa2 : ℕ
  /-- The size `|s + 1|`. -/
  ta : ℕ
  /-- The square `(s + 1)²`. -/
  ta2 : ℕ
  /-- The product `s P`. -/
  sP : ℕ × ℕ
  /-- The product `s C`. -/
  sC : ℕ × ℕ
  /-- The product `s D`. -/
  sD : ℕ × ℕ
  /-- The product `s² C`. -/
  s2C : ℕ × ℕ
  /-- The product `s² D`. -/
  s2D : ℕ × ℕ

/-- The shift `i - c` and its products with the cubic data `H`. -/
def shiftedPairs (H : HermitePairs) (i c : ℕ) : ShiftedPairs :=
  let neg := Nat.blt i c
  let σ := cond neg (Nat.sub c i) (Nat.sub i c)
  let τ := cond neg (Nat.sub σ 1) (Nat.add σ 1)
  let σ2 := Nat.mul σ σ
  ⟨neg, σ, σ2, τ, Nat.mul τ τ, shiftPair neg σ H.P, shiftPair neg σ H.C, shiftPair neg σ H.D,
    pairSmul σ2 H.C, pairSmul σ2 H.D⟩

/-- The shift, its size and the size of the next shift, from the definition. -/
private theorem shift_facts (i c : ℕ) :
    cond (Nat.blt i c) (-((cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c) : ℕ) : ℤ))
        ((cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c) : ℕ) : ℤ) = (i : ℤ) - c ∧
      ((cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c) : ℕ) : ℤ) = |(i : ℤ) - c| ∧
      ((cond (Nat.blt i c) (Nat.sub (cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c)) 1)
        (Nat.add (cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c)) 1) : ℕ) : ℤ) =
        |(i : ℤ) - c + 1| := by
  by_cases h : i < c
  · rw [show Nat.blt i c = true from Nat.blt_eq.mpr h]
    simp only [Bool.cond_true, Nat.sub_eq]
    rw [abs_of_neg (by omega : (i : ℤ) - c < 0), abs_of_nonpos (by omega : (i : ℤ) - c + 1 ≤ 0)]
    omega
  · rw [show Nat.blt i c = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.blt_eq.mp e)]
    simp only [Bool.cond_false, Nat.sub_eq, Nat.add_eq]
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ i - c), abs_of_nonneg (by omega : (0 : ℤ) ≤ i - c + 1)]
    omega

/-- The values of the shifted products. -/
private theorem shiftedPairs_spec (H : HermitePairs) (i c : ℕ) :
    let S := shiftedPairs H i c
    pairValue S.sP = ((i : ℤ) - c) * pairValue H.P ∧
      pairValue S.sC = ((i : ℤ) - c) * pairValue H.C ∧
      pairValue S.sD = ((i : ℤ) - c) * pairValue H.D ∧
      pairValue S.s2C = ((i : ℤ) - c) ^ 2 * pairValue H.C ∧
      pairValue S.s2D = ((i : ℤ) - c) ^ 2 * pairValue H.D ∧
      (S.sa : ℤ) = |(i : ℤ) - c| ∧ (S.sa2 : ℤ) = |(i : ℤ) - c| ^ 2 ∧
      (S.ta : ℤ) = |(i : ℤ) - c + 1| ∧ (S.ta2 : ℤ) = |(i : ℤ) - c + 1| ^ 2 := by
  obtain ⟨hs, hσ, hτ⟩ := shift_facts i c
  have hshift (x : ℕ × ℕ) : pairValue (shiftPair (Nat.blt i c)
      (cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c)) x) = ((i : ℤ) - c) * pairValue x := by
    rw [← hs]
    cases Nat.blt i c <;> simp only [shiftPair, pairValue, Bool.cond_true, Bool.cond_false,
      Nat.mul_eq, Nat.cast_mul] <;> ring
  have hsq : ((Nat.mul (cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c))
      (cond (Nat.blt i c) (Nat.sub c i) (Nat.sub i c)) : ℕ) : ℤ) = ((i : ℤ) - c) ^ 2 := by
    rw [Nat.mul_eq, Nat.cast_mul, hσ, abs_mul_abs_self, sq]
  simp only [shiftedPairs]
  refine ⟨hshift _, hshift _, hshift _, ?_, ?_, hσ, ?_, hτ, ?_⟩
  · rw [pairValue_pairSmul, hsq]
  · rw [pairValue_pairSmul, hsq]
  · rw [hsq, sq_abs]
  · rw [Nat.mul_eq, Nat.cast_mul, hτ, sq]

/-- The four forms `e₀, e₁, e₂, e₃` whose combinations are the controls. -/
structure ControlForms where
  /-- The form `e₀`. -/
  e0 : ℕ × ℕ
  /-- The form `e₁`. -/
  e1 : ℕ × ℕ
  /-- The form `e₂`. -/
  e2 : ℕ × ℕ
  /-- The form `e₃`. -/
  e3 : ℕ × ℕ

/-- Control `0`, the form `3 e₀`. -/
def ControlForms.control0 (E : ControlForms) : ℕ × ℕ := pairSmul 3 E.e0

/-- Control `1`, the form `3 e₀ + e₁`. -/
def ControlForms.control1 (E : ControlForms) : ℕ × ℕ := pairAdd (pairSmul 3 E.e0) E.e1

/-- Control `2`, the form `3 e₀ + 2 e₁ + e₂`. -/
def ControlForms.control2 (E : ControlForms) : ℕ × ℕ :=
  pairAdd (pairAdd (pairSmul 3 E.e0) (pairSmul 2 E.e1)) E.e2

/-- Control `3`, the form `3 (e₀ + e₁ + e₂ + e₃)`. -/
def ControlForms.control3 (E : ControlForms) : ℕ × ℕ :=
  pairSmul 3 (pairAdd (pairAdd (pairAdd E.e0 E.e1) E.e2) E.e3)

/-- The forms of `a p + b (x - c) p' + d (x - c)² p''` on the cubic data `H`, with the products
`S` of its shift. -/
def mainForms (a b d : ℤ) (H : HermitePairs) (S : ShiftedPairs) : ControlForms :=
  ⟨pairAdd (pairAdd (scalePair a H.A) (scalePair b S.sP)) (scalePair (2 * d) S.s2C),
    pairAdd (pairAdd (scalePair (a + b) H.P) (scalePair (2 * b + 4 * d) S.sC))
      (scalePair (6 * d) S.s2D),
    pairAdd (scalePair (a + 2 * b + 2 * d) H.C) (scalePair (3 * b + 12 * d) S.sD),
    scalePair (a + 3 * b + 6 * d) H.D⟩

/-- The bound `3 |b| |s| + 18 |d| s²` for the slope-error radius of control `0`. -/
def radiusBound0 (b d : ℤ) (S : ShiftedPairs) : ℕ :=
  Nat.add (Nat.mul (3 * b.natAbs) S.sa) (Nat.mul (18 * d.natAbs) S.sa2)

/-- The bound `|a + b| + (|b + 8 d| + |2 b + 4 d|) |s| + 6 |d| s²` for control `1`. -/
def radiusBound1 (a b d : ℤ) (S : ShiftedPairs) : ℕ :=
  Nat.add (Nat.add (a + b).natAbs
    (Nat.mul ((b + 8 * d).natAbs + (2 * b + 4 * d).natAbs) S.sa)) (Nat.mul (6 * d.natAbs) S.sa2)

/-- The bound `(|2 b + 4 d| + |a + 2 b + 2 d|) + (|2 b + 4 d| + |b - 4 d|) |s| + 6 |d| s²` for
control `2`. -/
def radiusBound2 (a b d : ℤ) (S : ShiftedPairs) : ℕ :=
  Nat.add (Nat.add ((2 * b + 4 * d).natAbs + (a + 2 * b + 2 * d).natAbs)
    (Nat.mul ((2 * b + 4 * d).natAbs + (b - 4 * d).natAbs) S.sa)) (Nat.mul (6 * d.natAbs) S.sa2)

/-- The bound `3 |b| |s + 1| + 18 |d| (s + 1)²` for control `3`. -/
def radiusBound3 (b d : ℤ) (S : ShiftedPairs) : ℕ :=
  Nat.add (Nat.mul (3 * b.natAbs) S.ta) (Nat.mul (18 * d.natAbs) S.ta2)

/-- The four lower controls of a differential expression. -/
structure LowerControls where
  /-- Lower control `0`. -/
  l0 : ℕ × ℕ
  /-- Lower control `1`. -/
  l1 : ℕ × ℕ
  /-- Lower control `2`. -/
  l2 : ℕ × ℕ
  /-- Lower control `3`. -/
  l3 : ℕ × ℕ

/-- The controls of `a p + b (x - c) p' + d (x - c)² p''` on the panel data `H` with shifted
products `S`, each lowered by the bound for its slope-error radius. -/
def lowerControls (a b d : ℤ) (H : HermitePairs) (S : ShiftedPairs) : LowerControls :=
  let E := mainForms a b d H S
  ⟨pairSub E.control0 (pairOfNat (Nat.mul (radiusBound0 b d S) residualBudget)),
    pairSub E.control1 (pairOfNat (Nat.mul (radiusBound1 a b d S) residualBudget)),
    pairSub E.control2 (pairOfNat (Nat.mul (radiusBound2 a b d S) residualBudget)),
    pairSub E.control3 (pairOfNat (Nat.mul (radiusBound3 b d S) residualBudget))⟩

/-- All four lower controls are nonnegative. -/
def lowerNonneg (L : LowerControls) : Bool :=
  pairNonneg L.l0 && pairNonneg L.l1 && pairNonneg L.l2 && pairNonneg L.l3

section Values

variable {i : ℕ} (hi : i < 8000) (a b d : ℤ) (c : ℕ)
include hi

private theorem pairValue_mainForms_control0 :
    pairValue (mainForms a b d (hermitePairs i) (shiftedPairs (hermitePairs i) i c)).control0 =
      hermiteDifferentialControl a b d ((i : ℤ) - c) (800 * valueInteger i)
        (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) 0 := by
  obtain ⟨hP, -, -, h2C, -⟩ := shiftedPairs_spec (hermitePairs i) i c
  rw [hermiteDifferentialControl, cubicDifferentialControl_apply_zero]
  simp only [ControlForms.control0, mainForms, pairValue_pairAdd, pairValue_scalePair,
    pairValue_pairSmul, hP, h2C, pairValue_hermitePairs_A hi, pairValue_hermitePairs_P hi,
    pairValue_hermitePairs_C hi]
  push_cast
  ring

private theorem pairValue_mainForms_control1 :
    pairValue (mainForms a b d (hermitePairs i) (shiftedPairs (hermitePairs i) i c)).control1 =
      hermiteDifferentialControl a b d ((i : ℤ) - c) (800 * valueInteger i)
        (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) 1 := by
  obtain ⟨hP, hC, -, h2C, h2D⟩ := shiftedPairs_spec (hermitePairs i) i c
  rw [hermiteDifferentialControl, cubicDifferentialControl_apply_one]
  simp only [ControlForms.control1, mainForms, pairValue_pairAdd, pairValue_scalePair,
    pairValue_pairSmul, hP, hC, h2C, h2D.1, pairValue_hermitePairs_A hi,
    pairValue_hermitePairs_P hi, pairValue_hermitePairs_C hi, pairValue_hermitePairs_D hi]
  push_cast
  ring

private theorem pairValue_mainForms_control2 :
    pairValue (mainForms a b d (hermitePairs i) (shiftedPairs (hermitePairs i) i c)).control2 =
      hermiteDifferentialControl a b d ((i : ℤ) - c) (800 * valueInteger i)
        (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) 2 := by
  obtain ⟨hP, hC, hD, h2C, h2D⟩ := shiftedPairs_spec (hermitePairs i) i c
  rw [hermiteDifferentialControl, cubicDifferentialControl_apply_two]
  simp only [ControlForms.control2, mainForms, pairValue_pairAdd, pairValue_scalePair,
    pairValue_pairSmul, hP, hC, hD, h2C, h2D.1, pairValue_hermitePairs_A hi,
    pairValue_hermitePairs_P hi, pairValue_hermitePairs_C hi, pairValue_hermitePairs_D hi]
  push_cast
  ring

private theorem pairValue_mainForms_control3 :
    pairValue (mainForms a b d (hermitePairs i) (shiftedPairs (hermitePairs i) i c)).control3 =
      hermiteDifferentialControl a b d ((i : ℤ) - c) (800 * valueInteger i)
        (800 * valueInteger (i + 1)) (slopeInteger i) (slopeInteger (i + 1)) 3 := by
  obtain ⟨hP, hC, hD, h2C, h2D⟩ := shiftedPairs_spec (hermitePairs i) i c
  rw [hermiteDifferentialControl, cubicDifferentialControl_apply_three]
  simp only [ControlForms.control3, mainForms, pairValue_pairAdd, pairValue_scalePair,
    pairValue_pairSmul, hP, hC, hD, h2C, h2D.1, pairValue_hermitePairs_A hi,
    pairValue_hermitePairs_P hi, pairValue_hermitePairs_C hi, pairValue_hermitePairs_D hi]
  push_cast
  ring

end Values

private theorem radius_le {g h u p q r p' q' r' : ℤ} (hg : g = p + q * u + r * u ^ 2)
    (hh : h = p' + q' * u + r' * u ^ 2) :
    |g| + |h| ≤ (|p| + |p'|) + (|q| + |q'|) * |u| + (|r| + |r'|) * |u| ^ 2 := by
  have hq (p q r : ℤ) : |p + q * u + r * u ^ 2| ≤ |p| + |q| * |u| + |r| * |u| ^ 2 := by
    calc |p + q * u + r * u ^ 2| ≤ |p| + |q * u| + |r * u ^ 2| := abs_add_three _ _ _
      _ = |p| + |q| * |u| + |r| * |u| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
  rw [hg, hh]
  linarith [hq p q r, hq p' q' r']

/-- The slope-error radius of control `0` is at most `3 |b| |s| + 18 |d| s²`. -/
private theorem slopeRadius_le_zero (a b d s : ℤ) :
    |hermiteDifferentialControl a b d s 0 0 1 0 0| +
        |hermiteDifferentialControl a b d s 0 0 0 1 0| ≤ 3 * |b| * |s| + 18 * |d| * |s| ^ 2 := by
  refine (radius_le (u := s) (p := 0) (q := 3 * b) (r := -(12 * d)) (p' := 0) (q' := 0)
    (r' := -(6 * d)) (g := hermiteDifferentialControl a b d s 0 0 1 0 0)
    (h := hermiteDifferentialControl a b d s 0 0 0 1 0)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_zero]; ring)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_zero]; ring)).trans
    (le_of_eq ?_)
  simp only [abs_zero, abs_neg, abs_mul, Nat.abs_ofNat]
  ring

/-- The slope-error radius of control `1` is at most
`|a + b| + (|b + 8 d| + |2 b + 4 d|) |s| + 6 |d| s²`. -/
private theorem slopeRadius_le_one (a b d s : ℤ) :
    |hermiteDifferentialControl a b d s 0 0 1 0 1| +
        |hermiteDifferentialControl a b d s 0 0 0 1 1| ≤
      |a + b| + (|b + 8 * d| + |2 * b + 4 * d|) * |s| + 6 * |d| * |s| ^ 2 := by
  refine (radius_le (u := s) (p := a + b) (q := -(b + 8 * d)) (r := -(6 * d)) (p' := 0)
    (q' := -(2 * b + 4 * d)) (r' := 0) (g := hermiteDifferentialControl a b d s 0 0 1 0 1)
    (h := hermiteDifferentialControl a b d s 0 0 0 1 1)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_one]; ring)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_one]; ring)).trans
    (le_of_eq ?_)
  simp only [abs_zero, abs_neg, abs_mul, Nat.abs_ofNat]
  ring

/-- The slope-error radius of control `2` is at most
`(|2 b + 4 d| + |a + 2 b + 2 d|) + (|2 b + 4 d| + |b - 4 d|) |s| + 6 |d| s²`. -/
private theorem slopeRadius_le_two (a b d s : ℤ) :
    |hermiteDifferentialControl a b d s 0 0 1 0 2| +
        |hermiteDifferentialControl a b d s 0 0 0 1 2| ≤
      (|2 * b + 4 * d| + |a + 2 * b + 2 * d|) + (|2 * b + 4 * d| + |b - 4 * d|) * |s| +
        6 * |d| * |s| ^ 2 := by
  refine (radius_le (u := s) (p := -(2 * b + 4 * d)) (q := -(2 * b + 4 * d)) (r := 0)
    (p' := -(a + 2 * b + 2 * d)) (q' := -(b - 4 * d)) (r' := 6 * d)
    (g := hermiteDifferentialControl a b d s 0 0 1 0 2)
    (h := hermiteDifferentialControl a b d s 0 0 0 1 2)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_two]; ring)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_two]; ring)).trans
    (le_of_eq ?_)
  simp only [abs_zero, abs_neg, abs_mul, Nat.abs_ofNat]
  ring

/-- The slope-error radius of control `3` is at most `3 |b| |s + 1| + 18 |d| (s + 1)²`. -/
private theorem slopeRadius_le_three (a b d s : ℤ) :
    |hermiteDifferentialControl a b d s 0 0 1 0 3| +
        |hermiteDifferentialControl a b d s 0 0 0 1 3| ≤
      3 * |b| * |s + 1| + 18 * |d| * |s + 1| ^ 2 := by
  refine (radius_le (u := s + 1) (p := 0) (q := 0) (r := 6 * d) (p' := 0) (q' := 3 * b)
    (r' := 12 * d) (g := hermiteDifferentialControl a b d s 0 0 1 0 3)
    (h := hermiteDifferentialControl a b d s 0 0 0 1 3)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_three]; ring)
    (by rw [hermiteDifferentialControl, cubicDifferentialControl_apply_three]; ring)).trans
    (le_of_eq ?_)
  simp only [abs_zero, abs_mul, Nat.abs_ofNat]
  ring

/-- The four lower controls on pairs are at most the integer lower controls of the panel. -/
theorem pairValue_lowerControls_le {i : ℕ} (hi : i < 8000) (a b d : ℤ) (c : ℕ) :
    let L := lowerControls a b d (hermitePairs i) (shiftedPairs (hermitePairs i) i c)
    pairValue L.l0 ≤ differentialLower a b d c i 0 ∧
      pairValue L.l1 ≤ differentialLower a b d c i 1 ∧
      pairValue L.l2 ≤ differentialLower a b d c i 2 ∧
      pairValue L.l3 ≤ differentialLower a b d c i 3 := by
  obtain ⟨-, -, -, -, -, hσ, hσ2, hτ, hτ2⟩ := shiftedPairs_spec (hermitePairs i) i c
  have hR : (0 : ℤ) ≤ residualBudget := by positivity
  simp only [lowerControls, differentialLower_eq, pairValue_pairSub, pairValue_pairOfNat,
    Nat.mul_eq, Nat.cast_mul, pairValue_mainForms_control0 hi, pairValue_mainForms_control1 hi,
    pairValue_mainForms_control2 hi, pairValue_mainForms_control3 hi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hR) _
  · simp only [radiusBound0, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
      Int.natCast_natAbs, hσ, hσ2, Nat.cast_ofNat]
    exact slopeRadius_le_zero a b d _
  · simp only [radiusBound1, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
      Int.natCast_natAbs, hσ, hσ2, Nat.cast_ofNat]
    exact slopeRadius_le_one a b d _
  · simp only [radiusBound2, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
      Int.natCast_natAbs, hσ, hσ2, Nat.cast_ofNat]
    exact slopeRadius_le_two a b d _
  · simp only [radiusBound3, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
      Int.natCast_natAbs, hτ, hτ2, Nat.cast_ofNat]
    exact slopeRadius_le_three a b d _

/-- A successful sign test gives the four integer control signs. -/
theorem lowerNonneg_spec {i c : ℕ} (hi : i < 8000) {a b d : ℤ}
    (h : lowerNonneg (lowerControls a b d (hermitePairs i)
      (shiftedPairs (hermitePairs i) i c)) = true) {c' : ℤ} (hc : (c : ℤ) = c') (k : Fin 4) :
    0 ≤ differentialLower a b d c' i k := by
  subst hc
  obtain ⟨h0, h1, h2, h3⟩ := pairValue_lowerControls_le hi a b d c
  simp only [lowerNonneg, Bool.and_eq_true, pairNonneg_iff] at h
  fin_cases k
  exacts [h.1.1.1.trans h0, h.1.1.2.trans h1, h.1.2.trans h2, h.2.trans h3]

end DeGregorio.Profiles.NonlinearWeightBounds
