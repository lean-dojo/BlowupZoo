/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.AngularCollected
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigMomentsFixed

/-!
# Fixed-point angular integrals of the compensation pairing

With `D = 2 · 4 ^ (l + l')`, `D` times the angular integral `∫₀^π aᵢ a'ⱼ Θₙ sin θ` is a signed
sum over the `2 (J + J')` natural weights of `collectedAngularTerms` (packed convolutions of the
integer Legendre cosine coefficients) of pair moments at the collected frequency and the frequency
of `Θₙ`. `angularMomentRat w` rounds its rational part on the grid `2 ^ (-(w + 1))`,
`angularMomentPi` is four times its `π` part (an integer), and the error is at most the weight
sum `angularMomentWeight` (`abs_compensationAngularIntegral_sub_fixed_le`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open CAS.Numerics

/-- The rational moments of a run of scaled terms against `t`, on the grid `2 ^ (-(w + 1))`. -/
def scaledRatFixed (w N : ℕ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) (t : TrigTerm) : ℤ :=
  ∑ k ∈ range N, (wt k : ℤ) * pairRatFixed w s t.isSin (f k) t.freq

/-- Four times the `π` moments of a run of scaled terms against `t`. -/
def scaledPiInt (N : ℕ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) (t : TrigTerm) : ℤ :=
  ∑ k ∈ range N, (wt k : ℤ) * pairPiInt s t.isSin (f k) t.freq

/-- The weight sum of a run of scaled terms. -/
def scaledWeight (N : ℕ) (wt : ℕ → ℕ) : ℕ := ∑ k ∈ range N, wt k

/-- The rational part of the moment of a scaled series times a unit-coefficient term is the weighted
sum of pairwise rational moments. -/
theorem ratMoment_sum_scaledTerms (N : ℕ) (c : ℚ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool)
    {t : TrigTerm} (ht : t.coeff = 1) :
    ((trigTermsMul (scaledTerms N c wt f s) [t]).map TrigTerm.ratMoment).sum =
      c * ∑ k ∈ range N, (wt k : ℚ) * pairRatMoment s t.isSin (f k) t.freq := by
  rw [ratMoment_sum_trigTermsMul_singleton, scaledTerms, ht]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      sum_range_succ, mul_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- The π coefficient of the moment of a scaled series times a unit-coefficient term is the weighted
sum of pairwise π coefficients. -/
theorem piMoment_sum_scaledTerms (N : ℕ) (c : ℚ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool)
    {t : TrigTerm} (ht : t.coeff = 1) :
    ((trigTermsMul (scaledTerms N c wt f s) [t]).map TrigTerm.piMoment).sum =
      c * ∑ k ∈ range N, (wt k : ℚ) * pairPiMoment s t.isSin (f k) t.freq := by
  rw [piMoment_sum_trigTermsMul_singleton, scaledTerms, ht]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      sum_range_succ, mul_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring

/-- One run: the rounded rational moments are within `|c|` times the weight sum. -/
theorem abs_ratMoment_scaledTerms_sub_le (w N : ℕ) (c : ℚ) (wt : ℕ → ℕ) (f : ℕ → ℤ)
    (s : Bool) {t : TrigTerm} (ht : t.coeff = 1) :
    |2 ^ (w + 1) * ((trigTermsMul (scaledTerms N c wt f s) [t]).map TrigTerm.ratMoment).sum -
        c * scaledRatFixed w N wt f s t| ≤ |c| * scaledWeight N wt := by
  rw [ratMoment_sum_scaledTerms N c wt f s ht, scaledRatFixed, scaledWeight]
  push_cast
  have e : 2 ^ (w + 1) * (c * ∑ k ∈ range N, (wt k : ℚ) * pairRatMoment s t.isSin (f k) t.freq) -
      c * ∑ k ∈ range N, (wt k : ℚ) * (pairRatFixed w s t.isSin (f k) t.freq : ℚ) =
      -(c * ∑ k ∈ range N, (wt k : ℚ) * ((pairRatFixed w s t.isSin (f k) t.freq : ℚ) -
        2 ^ (w + 1) * pairRatMoment s t.isSin (f k) t.freq)) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e, abs_neg, abs_mul]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, Nat.abs_cast]
  have := abs_pairRatFixed_sub_le w s t.isSin (f k) t.freq
  have hw : (0 : ℚ) ≤ wt k := Nat.cast_nonneg _
  nlinarith

/-- One run: four times the `π` moments is `c` times an integer. -/
theorem piMoment_scaledTerms_eq (N : ℕ) (c : ℚ) (wt : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool)
    {t : TrigTerm} (ht : t.coeff = 1) :
    4 * ((trigTermsMul (scaledTerms N c wt f s) [t]).map TrigTerm.piMoment).sum =
      c * scaledPiInt N wt f s t := by
  rw [piMoment_sum_scaledTerms N c wt f s ht, scaledPiInt]
  push_cast
  simp only [pairPiInt_eq, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- The signed sum of two runs, combined over the common denominator `D`. -/
theorem abs_two_runs_sub_le {X D c₁ c₂ s₁ s₂ R₁ R₂ A₁ A₂ W₁ W₂ A : ℚ} (hD : 0 ≤ D)
    (hc₁ : D * c₁ = s₁) (hc₂ : D * c₂ = s₂) (hs₁ : |s₁| = 1) (hs₂ : |s₂| = 1)
    (h₁ : |X * R₁ - c₁ * A₁| ≤ |c₁| * W₁) (h₂ : |X * R₂ - c₂ * A₂| ≤ |c₂| * W₂)
    (hA : A = s₁ * A₁ + s₂ * A₂) : |X * D * (R₁ + R₂) - A| ≤ W₁ + W₂ := by
  have e : X * D * (R₁ + R₂) - A = D * (X * R₁ - c₁ * A₁) + D * (X * R₂ - c₂ * A₂) := by
    rw [hA, ← hc₁, ← hc₂]
    ring
  have hd₁ : D * |c₁| = 1 := by rw [← abs_of_nonneg hD, ← abs_mul, hc₁, hs₁]
  have hd₂ : D * |c₂| = 1 := by rw [← abs_of_nonneg hD, ← abs_mul, hc₂, hs₂]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hD]
  calc D * |X * R₁ - c₁ * A₁| + D * |X * R₂ - c₂ * A₂|
      ≤ D * (|c₁| * W₁) + D * (|c₂| * W₂) := by gcongr
    _ = W₁ + W₂ := by rw [← mul_assoc, ← mul_assoc, hd₁, hd₂, one_mul, one_mul]

/-- The `π` parts of two runs over the common denominator `D`. -/
theorem four_mul_two_runs_eq {D c₁ c₂ s₁ s₂ P₁ P₂ B₁ B₂ B : ℚ} (hc₁ : D * c₁ = s₁)
    (hc₂ : D * c₂ = s₂) (h₁ : 4 * P₁ = c₁ * B₁) (h₂ : 4 * P₂ = c₂ * B₂)
    (hB : B = s₁ * B₁ + s₂ * B₂) : 4 * D * (P₁ + P₂) = B := by
  rw [hB, ← hc₁, ← hc₂]
  linear_combination D * h₁ + D * h₂

/-- The signed combination of the two runs of `collectedAngularTerms`, for a run evaluator `P`
of the factors `(J, J', u, v)` of the run weights `packedConvolution J J' u v`, the frequencies
and the kind, and a sign map `neg`. -/
def collectedAngularSum {β : Type*} [Add β] [Zero β] (neg : β → β)
    (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℤ) → Bool → β) (k : ModeKind) (l : ℕ)
    (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : β :=
  let J := l / 2 + 1
  let J' := l' / 2 + 1
  let a := l % 2
  let b := l' % 2
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    P J J' (angularCoeff l) (angularCoeff l') (plusFreq a b) false +
    P J J' (angularCoeff l) (reverseCoeffs J' (angularCoeff l')) (minusFreq J' a b) false
  | 0, 1 =>
    neg (P J J' (angularCoeff l) (angularSinCoeff l') (plusFreq a b) true) +
    P J J' (angularCoeff l) (reverseCoeffs J' (angularSinCoeff l')) (minusFreq J' a b) true
  | 1, 0 =>
    neg (P J' J (angularCoeff l') (angularSinCoeff l) (plusFreq b a) true) +
    P J' J (angularCoeff l') (reverseCoeffs J (angularSinCoeff l)) (minusFreq J b a) true
  | 1, 1 =>
    P J J' (angularSinCoeff l) (reverseCoeffs J' (angularSinCoeff l')) (minusFreq J' a b) false +
    neg (P J J' (angularSinCoeff l) (angularSinCoeff l') (plusFreq a b) false)
  | _, _ => 0

/-- The rational part of `2 ^ (w + 1) D ∫₀^π aᵢ a'ⱼ Θₙ sin θ`, rounded. -/
def angularMomentRat (w : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (n : ℕ) : ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledRatFixed w (J + J') (packedConvolution J J' u v) f s
      (compensationModeTerm (compensationSlot i j) n)) k l k' l' i j

/-- Four times the `π` part of `D ∫₀^π aᵢ a'ⱼ Θₙ sin θ`. -/
def angularMomentPi (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledPiInt (J + J') (packedConvolution J J' u v) f s
      (compensationModeTerm (compensationSlot i j) n)) k l k' l' i j

/-- The error budget of `angularMomentRat`: the weight sum of the two runs. -/
def angularMomentWeight (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  collectedAngularSum id (fun J J' u v _ _ ↦ scaledWeight (J + J') (packedConvolution J J' u v))
    k l k' l' i j

/-- Every compensation angular mode term has coefficient one. -/
theorem compensationModeTerm_coeff (slot : Fin 6) (n : ℕ) :
    (compensationModeTerm slot n).coeff = 1 := by
  fin_cases slot <;> rfl

/-- Every basis-frame angular component selects a zonal harmonic, its derivative, or the zero
factor. -/
theorem angularFactorKind_cases (k : ModeKind) (i : Fin 3) :
    angularFactorKind k i = 0 ∨ angularFactorKind k i = 1 ∨ angularFactorKind k i = 2 := by
  cases k <;> fin_cases i <;> simp [angularFactorKind]

/-- Multiplication of term lists distributes over concatenation in its left input. -/
theorem trigTermsMul_append_left (l₁ l₂ m : List TrigTerm) :
    trigTermsMul (l₁ ++ l₂) m = trigTermsMul l₁ m ++ trigTermsMul l₂ m := by
  simp [trigTermsMul, List.flatMap_append]

/-- The rational part: within the weight sum on the grid `2 ^ (-(w + 1))`. -/
theorem abs_ratMoment_collected_sub_le (w : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) :
    |2 ^ (w + 1) * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.ratMoment).sum -
        angularMomentRat w k l k' l' i j n| ≤ angularMomentWeight k l k' l' i j := by
  have ht := compensationModeTerm_coeff (compensationSlot i j) n
  set t := compensationModeTerm (compensationSlot i j) n
  have hD : (0 : ℚ) ≤ 2 * 4 ^ (l + l') := by positivity
  have hc : (2 * 4 ^ (l + l') : ℚ) * (1 / (2 * 4 ^ (l + l'))) = 1 := by field_simp
  have hc' : (2 * 4 ^ (l + l') : ℚ) * -(1 / (2 * 4 ^ (l + l'))) = -1 := by field_simp
  have one : |(1 : ℚ)| = 1 := abs_one
  have mone : |(-1 : ℚ)| = 1 := by norm_num
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [collectedAngularTerms, angularMomentRat, angularMomentWeight,
      collectedAngularSum, h₁, h₂, trigTermsMul_append_left, List.map_append, List.sum_append,
      id] <;>
    push_cast
  · exact abs_two_runs_sub_le hD hc hc one one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · exact abs_two_runs_sub_le hD hc' hc mone one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · exact abs_two_runs_sub_le hD hc' hc mone one
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · exact abs_two_runs_sub_le hD hc hc' one mone
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht)
      (abs_ratMoment_scaledTerms_sub_le w _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]

/-- The `π` part is exact: four times it is `angularMomentPi` over `D`. -/
theorem four_mul_piMoment_collected_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) :
    4 * (2 * 4 ^ (l + l')) *
        ((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.piMoment).sum =
        angularMomentPi k l k' l' i j n := by
  have ht := compensationModeTerm_coeff (compensationSlot i j) n
  set t := compensationModeTerm (compensationSlot i j) n
  have hc : (2 * 4 ^ (l + l') : ℚ) * (1 / (2 * 4 ^ (l + l'))) = 1 := by field_simp
  have hc' : (2 * 4 ^ (l + l') : ℚ) * -(1 / (2 * 4 ^ (l + l'))) = -1 := by field_simp
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [collectedAngularTerms, angularMomentPi, collectedAngularSum, h₁, h₂,
      trigTermsMul_append_left, List.map_append, List.sum_append] <;>
    push_cast
  · exact four_mul_two_runs_eq hc hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · exact four_mul_two_runs_eq hc' hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · exact four_mul_two_runs_eq hc' hc (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · exact four_mul_two_runs_eq hc hc' (piMoment_scaledTerms_eq _ _ _ _ _ ht)
      (piMoment_scaledTerms_eq _ _ _ _ _ ht) (by ring)
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]
  · simp [trigTermsMul]

/-- For degrees `l, l' ≤ 99` the angular integral of the compensation pairing, scaled by
`2 ^ (w + 1) · 2 · 4 ^ (l + l')`, is `angularMomentRat w + π 2 ^ (w + 1) angularMomentPi / 4`
within the weight sum `angularMomentWeight`. -/
theorem abs_compensationAngularIntegral_sub_fixed_le (w : ℕ) (k : ModeKind) {l : ℕ}
    (hl : l ≤ 99) (k' : ModeKind) {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3) (n : ℕ) :
    |2 ^ (w + 1) * (2 * 4 ^ (l + l')) * compensationAngularIntegral k l k' l' i j n -
        (angularMomentRat w k l k' l' i j n +
          Real.pi * 2 ^ (w + 1) * angularMomentPi k l k' l' i j n / 4)| ≤
      angularMomentWeight k l k' l' i j := by
  rw [compensationAngularIntegral_eq_collected k hl k' hl']
  set R := ((trigTermsMul (collectedAngularTerms k l k' l' i j)
    [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.ratMoment).sum
  set P := ((trigTermsMul (collectedAngularTerms k l k' l' i j)
    [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.piMoment).sum
  have hR := abs_ratMoment_collected_sub_le w k l k' l' i j n
  have hP := four_mul_piMoment_collected_eq k l k' l' i j n
  have hP' : (4 * (2 * 4 ^ (l + l')) * (P : ℝ)) = (angularMomentPi k l k' l' i j n : ℝ) := by
    exact_mod_cast hP
  have e : 2 ^ (w + 1) * (2 * 4 ^ (l + l')) * ((R : ℝ) + Real.pi * (P : ℝ)) -
      ((angularMomentRat w k l k' l' i j n : ℝ) +
        Real.pi * 2 ^ (w + 1) * angularMomentPi k l k' l' i j n / 4) =
      (((2 ^ (w + 1) * (2 * 4 ^ (l + l')) * R - angularMomentRat w k l k' l' i j n : ℚ)) : ℝ) := by
    push_cast
    linear_combination (Real.pi * 2 ^ (w + 1) / 4) * hP'
  rw [e, ← Rat.cast_abs]
  exact_mod_cast hR

end NavierStokes.Nonuniqueness.Ball
