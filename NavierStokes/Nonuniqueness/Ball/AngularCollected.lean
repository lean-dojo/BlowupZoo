/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.AngularTrigTerms
public import PDE.Analysis.SpecialFunctions.Legendre.IntegerCosineSeries
public import PDE.Analysis.SpecialFunctions.Trigonometric.CosineProducts

/-!
# The angular factors as natural-number series

For degrees `l ≤ 99`, `4 ^ l S_l(θ) = ∑_{j ≤ l/2} angularCoeff l j cos ((2j + ε) θ)` with
`ε = l mod 2` and natural coefficients (`four_pow_mul_zonalHarmonic`), and
`4 ^ l S_l'(θ) = -∑_{j ≤ l/2} angularSinCoeff l j sin ((2j + ε) θ)`
(`four_pow_mul_zonalHarmonicDeriv`). Products of two angular factors are therefore collected by
frequency with packed convolutions (`sum_cos_mul_sum_cos` and its sine forms):
`collectedAngularTerms` has `2 (J + J')` terms and evaluates to `aᵢ a'ⱼ`
(`trigTermsEval_collectedAngularTerms`), and the angular integrals of the compensation pairing
are its moments against the angular modes (`compensationAngularIntegral_eq_collected`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open CAS.Numerics

/-- The natural coefficient of `cos ((2j + l mod 2) θ)` in `4 ^ l S_l(θ)`. -/
def angularCoeff (l j : ℕ) : ℕ :=
  if l % 2 = 0 then evenCosineInt (l / 2) j else oddCosineInt (l / 2) j

/-- The natural coefficient of `-sin ((2j + l mod 2) θ)` in `4 ^ l S_l'(θ)`. -/
def angularSinCoeff (l j : ℕ) : ℕ := angularCoeff l j * (2 * j + l % 2)

/-- Through degree 99, multiplying the zonal harmonic by `4^l` gives its integer cosine expansion at
frequencies `2j + l % 2`. -/
theorem four_pow_mul_zonalHarmonic {l : ℕ} (hl : l ≤ 99) (θ : ℝ) :
    4 ^ l * zonalHarmonic l θ =
      ∑ j ∈ range (l / 2 + 1), (angularCoeff l j : ℝ) * Real.cos ((2 * j + l % 2 : ℕ) * θ) := by
  rcases Nat.even_or_odd l with ⟨N, rfl⟩ | ⟨N, rfl⟩
  · have hN : N < 50 := by omega
    rw [← two_mul, zonalHarmonic_even_eq_series hN, mul_sum]
    have h2 : 2 * N / 2 = N := by omega
    have h3 : 2 * N % 2 = 0 := by omega
    rw [h2]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [angularCoeff, h3, ↓reduceIte, h2, Nat.add_zero]
    rw [evenCosineCoefficient_eq]
    push_cast
    field_simp
  · have hN : N < 50 := by omega
    rw [zonalHarmonic_odd_eq_series hN, mul_sum]
    have h2 : (2 * N + 1) / 2 = N := by omega
    have h3 : (2 * N + 1) % 2 = 1 := by omega
    rw [h2]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [angularCoeff, h3, one_ne_zero, ↓reduceIte, h2]
    rw [oddCosineCoefficient_eq]
    push_cast
    field_simp

/-- Through degree 99, multiplying the zonal-harmonic derivative by `4^l` gives the negative integer
sine expansion with the frequency factors included. -/
theorem four_pow_mul_zonalHarmonicDeriv {l : ℕ} (hl : l ≤ 99) (θ : ℝ) :
    4 ^ l * zonalHarmonicDeriv l θ =
      -∑ j ∈ range (l / 2 + 1), (angularSinCoeff l j : ℝ) * Real.sin ((2 * j + l % 2 : ℕ) * θ) := by
  have hfun : (fun t ↦ 4 ^ l * zonalHarmonic l t) = fun t ↦ ∑ j ∈ range (l / 2 + 1),
      (angularCoeff l j : ℝ) * Real.cos ((2 * j + l % 2 : ℕ) * t) :=
    funext fun t ↦ four_pow_mul_zonalHarmonic hl t
  have h1 : HasDerivAt (fun t ↦ 4 ^ l * zonalHarmonic l t) (4 ^ l * zonalHarmonicDeriv l θ) θ :=
    (hasDerivAt_zonalHarmonic l θ).const_mul _
  have h2 : HasDerivAt (fun t ↦ ∑ j ∈ range (l / 2 + 1),
      (angularCoeff l j : ℝ) * Real.cos ((2 * j + l % 2 : ℕ) * t))
      (∑ j ∈ range (l / 2 + 1), (angularCoeff l j : ℝ) *
        (-Real.sin ((2 * j + l % 2 : ℕ) * θ) * (2 * j + l % 2 : ℕ))) θ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h := ((hasDerivAt_id θ).const_mul ((2 * j + l % 2 : ℕ) : ℝ)).cos
    simp only [id, mul_one] at h
    exact h.const_mul _
  rw [hfun] at h1
  rw [h1.unique h2, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold angularSinCoeff
  push_cast
  ring

/-! ### Collected products of two angular factors -/

/-- The terms `c · w k · trig (f k θ)`, `k < N`. -/
def scaledTerms (N : ℕ) (c : ℚ) (w : ℕ → ℕ) (f : ℕ → ℤ) (isSin : Bool) : List TrigTerm :=
  (List.range N).map fun k ↦ ⟨c * w k, f k, isSin⟩

/-- The scaled term list evaluates to the weighted sine or cosine series with its rational
prefactor. -/
theorem trigTermsEval_scaledTerms (N : ℕ) (c : ℚ) (w : ℕ → ℕ) (f : ℕ → ℤ) (isSin : Bool)
    (θ : ℝ) : trigTermsEval (scaledTerms N c w f isSin) θ =
      c * ∑ k ∈ range N, (w k : ℝ) *
        (if isSin then Real.sin ((f k : ℝ) * θ) else Real.cos ((f k : ℝ) * θ)) := by
  unfold scaledTerms
  induction N with
  | zero => simp [trigTermsEval]
  | succ N ih =>
    rw [List.range_succ, List.map_append, trigTermsEval_append, ih, sum_range_succ, mul_add]
    congr 1
    simp only [List.map_cons, List.map_nil, trigTermsEval_cons, trigTermsEval_nil, add_zero,
      TrigTerm.eval]
    push_cast
    ring

/-- The kind of an angular factor: `0` for `S_l` (cosines), `1` for `S_l'` (sines), `2` for a
vanishing factor. -/
def angularFactorKind : ModeKind → Fin 3 → ℕ
  | .meridional, i => i.val
  | .azimuthal, i => if i = 2 then 1 else 2

/-- A basis-frame angular component is the zonal harmonic, its derivative, or zero according to its
angular factor kind. -/
theorem basisFrameAngular_eq_kind (k : ModeKind) (l : ℕ) (θ : ℝ) (i : Fin 3) :
    basisFrameAngular k l θ i =
      if angularFactorKind k i = 0 then zonalHarmonic l θ
      else if angularFactorKind k i = 1 then zonalHarmonicDeriv l θ else 0 := by
  cases k <;> fin_cases i <;> simp [basisFrameAngular, angularFactorKind]

/-- The sum terms (`+` frequencies `2k + a + b`) of a collected product. -/
def plusFreq (a b : ℕ) (k : ℕ) : ℤ := ((2 * k + a + b : ℕ) : ℤ)

/-- The difference terms (frequencies `2 (d - (J' - 1)) + a - b`) of a collected product. -/
def minusFreq (J' a b : ℕ) (d : ℕ) : ℤ := 2 * ((d : ℤ) - (J' - 1)) + a - b

/-- The product `4 ^ (l + l') aᵢ(θ) a'ⱼ(θ)` of two angular factors as a list of terms collected by
frequency, scaled back by `4 ^ -(l + l')`. -/
def collectedAngularTerms (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    List TrigTerm :=
  let c : ℚ := 1 / (2 * 4 ^ (l + l'))
  let J := l / 2 + 1
  let J' := l' / 2 + 1
  let a := l % 2
  let b := l' % 2
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    scaledTerms (J + J') c (packedConvolution J J' (angularCoeff l) (angularCoeff l'))
      (plusFreq a b) false ++
    scaledTerms (J + J') c (packedConvolution J J' (angularCoeff l)
      (reverseCoeffs J' (angularCoeff l'))) (minusFreq J' a b) false
  | 0, 1 =>
    scaledTerms (J + J') (-c) (packedConvolution J J' (angularCoeff l) (angularSinCoeff l'))
      (plusFreq a b) true ++
    scaledTerms (J + J') c (packedConvolution J J' (angularCoeff l)
      (reverseCoeffs J' (angularSinCoeff l'))) (minusFreq J' a b) true
  | 1, 0 =>
    scaledTerms (J' + J) (-c) (packedConvolution J' J (angularCoeff l') (angularSinCoeff l))
      (plusFreq b a) true ++
    scaledTerms (J' + J) c (packedConvolution J' J (angularCoeff l')
      (reverseCoeffs J (angularSinCoeff l))) (minusFreq J b a) true
  | 1, 1 =>
    scaledTerms (J + J') c (packedConvolution J J' (angularSinCoeff l)
      (reverseCoeffs J' (angularSinCoeff l'))) (minusFreq J' a b) false ++
    scaledTerms (J + J') (-c) (packedConvolution J J' (angularSinCoeff l) (angularSinCoeff l'))
      (plusFreq a b) false
  | _, _ => []

/-- The collected terms evaluate to the product of the two angular factors. -/
theorem trigTermsEval_collectedAngularTerms (k : ModeKind) {l : ℕ} (hl : l ≤ 99)
    (k' : ModeKind) {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3) (θ : ℝ) :
    trigTermsEval (collectedAngularTerms k l k' l' i j) θ =
      basisFrameAngular k l θ i * basisFrameAngular k' l' θ j := by
  have hS : zonalHarmonic l θ = (∑ j ∈ range (l / 2 + 1),
      (angularCoeff l j : ℝ) * Real.cos ((2 * j + l % 2 : ℕ) * θ)) / 4 ^ l := by
    rw [← four_pow_mul_zonalHarmonic hl θ]; field_simp
  have hS' : zonalHarmonic l' θ = (∑ j ∈ range (l' / 2 + 1),
      (angularCoeff l' j : ℝ) * Real.cos ((2 * j + l' % 2 : ℕ) * θ)) / 4 ^ l' := by
    rw [← four_pow_mul_zonalHarmonic hl' θ]; field_simp
  have hD : zonalHarmonicDeriv l θ = -(∑ j ∈ range (l / 2 + 1),
      (angularSinCoeff l j : ℝ) * Real.sin ((2 * j + l % 2 : ℕ) * θ)) / 4 ^ l := by
    rw [← four_pow_mul_zonalHarmonicDeriv hl θ]; field_simp
  have hD' : zonalHarmonicDeriv l' θ = -(∑ j ∈ range (l' / 2 + 1),
      (angularSinCoeff l' j : ℝ) * Real.sin ((2 * j + l' % 2 : ℕ) * θ)) / 4 ^ l' := by
    rw [← four_pow_mul_zonalHarmonicDeriv hl' θ]; field_simp
  have hpow : (4 : ℝ) ^ (l + l') = 4 ^ l * 4 ^ l' := pow_add _ _ _
  have hplus (a b : ℕ) (k : ℕ) : ((plusFreq a b k : ℤ) : ℝ) = ((2 * k + a + b : ℕ) : ℝ) := by
    unfold plusFreq; push_cast; ring
  rw [basisFrameAngular_eq_kind, basisFrameAngular_eq_kind]
  unfold collectedAngularTerms
  rcases hki : angularFactorKind k i with _ | _ | ki <;>
    rcases hkj : angularFactorKind k' j with _ | _ | kj <;>
    simp only [trigTermsEval_append, trigTermsEval_scaledTerms, Bool.false_eq_true,
      ↓reduceIte, hplus, Nat.succ_ne_zero, trigTermsEval_nil, minusFreq]
  · rw [hS, hS', div_mul_div_comm, sum_cos_mul_sum_cos, ← hpow]
    push_cast
    ring
  · rw [hS, hD', div_mul_div_comm, mul_neg, sum_cos_mul_sum_sin, ← hpow]
    push_cast
    ring
  · simp
  · have hc : (-∑ j ∈ range (l / 2 + 1), (angularSinCoeff l j : ℝ) *
          Real.sin ((2 * j + l % 2 : ℕ) * θ)) *
        ∑ j ∈ range (l' / 2 + 1), (angularCoeff l' j : ℝ) * Real.cos ((2 * j + l' % 2 : ℕ) * θ) =
        -((∑ j ∈ range (l' / 2 + 1), (angularCoeff l' j : ℝ) *
          Real.cos ((2 * j + l' % 2 : ℕ) * θ)) * ∑ j ∈ range (l / 2 + 1),
            (angularSinCoeff l j : ℝ) * Real.sin ((2 * j + l % 2 : ℕ) * θ)) := by ring
    rw [hD, hS', div_mul_div_comm, hc, sum_cos_mul_sum_sin, ← hpow]
    rw [show l' / 2 + 1 + (l / 2 + 1) = l / 2 + 1 + (l' / 2 + 1) by ring]
    push_cast
    ring
  · rw [hD, hD', div_mul_div_comm, neg_mul_neg, sum_sin_mul_sum_sin, ← hpow]
    push_cast
    ring
  · simp
  · simp
  · simp
  · simp

/-- For degrees `l, l' ≤ 99` the angular integral of the compensation pairing is the moment of
the collected product times the angular mode: a rational number plus `π` times a rational number,
from `2 (J + J')` collected terms. -/
theorem compensationAngularIntegral_eq_collected (k : ModeKind) {l : ℕ} (hl : l ≤ 99)
    (k' : ModeKind) {l' : ℕ} (hl' : l' ≤ 99) (i j : Fin 3) (n : ℕ) :
    compensationAngularIntegral k l k' l' i j n =
      (((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.ratMoment).sum : ℚ) +
        Real.pi * (((trigTermsMul (collectedAngularTerms k l k' l' i j)
          [compensationModeTerm (compensationSlot i j) n]).map TrigTerm.piMoment).sum : ℚ) := by
  rw [← integral_trigTermsEval_mul_sin, compensationAngularIntegral]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [trigTermsEval_trigTermsMul, trigTermsEval_collectedAngularTerms k hl k' hl',
    compensationAngularMode_eq_term, trigTermsEval_cons, trigTermsEval_nil, add_zero]

end NavierStokes.Nonuniqueness.Ball
