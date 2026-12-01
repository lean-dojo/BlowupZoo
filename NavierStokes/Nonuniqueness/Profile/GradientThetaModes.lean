/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientModes

/-!
# The angular sums of the gradient in plain trigonometric modes

The angular sums of `GradientModes` with transformed modes are combinations of the replaced modes
`B 0 (2 j)`, `B 1 (2 j)` and `B 0 (2 k + 1)` themselves, with the conversion numerators and simple
factors: derivatives bring the factors `-2 j` and `(2 j) ^ 2`
(`gradientThetaY_derivModes`, `gradientThetaPol_derivModes`), the quotient
`cos θ sin (2 j θ) / sin θ = ∑_{s < j} (cos ((2 s + 2) θ) + cos (2 s θ))` gives, after summation by
parts, the tails `T l k = ∑_{j ≥ k} 2 j conv l j` (`gradientThetaPol_divSinModes_mulModes`), and
`∂_θ sin ((2 l + 1) θ) - cos θ sin ((2 l + 1) θ) / sin θ` is the combination
`(2 l + 1) cos ((2 l + 1) θ) - ∑_{k ≤ l} cos ((2 k + 1) θ) - ∑_{k < l} cos ((2 k + 1) θ)`
(`gradientThetaSw_derivModes_sub`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {L : ℕ}

/-- The tail `∑_{k ≤ j ≤ L} 2 j conv l j` of the polar conversion. -/
def gradientConversionTail (L : ℕ) (l : Fin L) (k : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), if k ≤ (j : ℕ) then
    2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) else 0

/-- The radial angular conversion sum differentiates to the sine modes `B 1 (2*j)` with
coefficient `-2*j * conversionNumerator L l j / 2^(4*L)`, for `j ≤ L`. -/
theorem gradientThetaY_derivModes (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    gradientThetaY L l (derivModes B) = ∑ j : Fin (L + 1),
      (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * (-(2 * (j : ℝ)) * B 1 (2 * j)) := by
  simp only [gradientThetaY, derivModes_zero, Nat.cast_mul, Nat.cast_ofNat]

/-- Differentiating the polar angular sum gives the cosine modes `B 0 (2*j)` with coefficient
`(2*j)^2 * conversionNumerator L l j / 2^(4*L)`, for `j ≤ L`. -/
theorem gradientThetaPol_derivModes (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    gradientThetaPol L l (derivModes B) = ∑ j : Fin (L + 1),
      (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) * ((2 * (j : ℝ)) ^ 2 * B 0 (2 * j)) := by
  simp only [gradientThetaPol, derivModes_one, Nat.cast_mul, Nat.cast_ofNat]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- The quotient `cos θ sin (2 j θ) / sin θ = ∑_{s < j} (cos ((2 s + 2) θ) + cos (2 s θ))`. -/
private theorem divSinModes_mulModes_even (B : Fin 2 → ℕ → ℝ) (j : ℕ) :
    divSinModes (mulModes 0 1 B) 1 (2 * j) =
      ∑ s ∈ range j, (B 0 (2 * (s + 1)) + B 0 (2 * s)) := by
  induction j with
  | zero => simp [divSinModes_one_zero]
  | succ j ih =>
    have h : Nat.dist 1 (2 * j + 1) = 2 * j := by unfold Nat.dist; omega
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, divSinModes_one_add_two, ih, mulModes_cos_cos, h,
      sum_range_succ, show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
    ring

/-- The quotient `cos θ sin ((2 l + 1) θ) / sin θ = ∑_{s ≤ l} cos ((2 s + 1) θ) +
∑_{s < l} cos ((2 s + 1) θ)`. -/
private theorem divSinModes_mulModes_odd (B : Fin 2 → ℕ → ℝ) (l : ℕ) :
    divSinModes (mulModes 0 1 B) 1 (2 * l + 1) =
      ∑ s ∈ range (l + 1), B 0 (2 * s + 1) + ∑ s ∈ range l, B 0 (2 * s + 1) := by
  induction l with
  | zero => simp [divSinModes_one_one, mulModes_cos_cos, Nat.dist]
  | succ l ih =>
    have h : Nat.dist 1 (2 * l + 2) = 2 * l + 1 := by unfold Nat.dist; omega
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, divSinModes_one_add_two, ih, mulModes_cos_cos,
      show 2 * l + 1 + 1 = 2 * l + 2 by ring, h, sum_range_succ _ (l + 1), sum_range_succ _ l,
      show 2 * l + 2 + 1 = 2 * (l + 1) + 1 by ring]
    ring

/-- Swapping `∑_{j < N} d j ∑_{s < j} g s` into `∑_{s < N} (∑_{s < j < N} d j) g s`. -/
private theorem sum_mul_sum_range_swap (N : ℕ) (d g : ℕ → ℝ) :
    ∑ j ∈ range N, d j * ∑ s ∈ range j, g s =
      ∑ s ∈ range N, (∑ j ∈ range N, if s + 1 ≤ j then d j else 0) * g s := by
  simp only [mul_sum, range_eq_Ico]
  rw [← sum_Ico_Ico_comm' 0 N fun s j ↦ d j * g s]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_mul, ← sum_filter]
  congr 2
  ext j
  simp only [mem_Ico, mem_filter]
  omega

/-- Summation by parts for the polar quotient: `∑_{j < N} d j ∑_{s < j} (b (s + 1) + b s)`
collects, at `b k`, the tails `T k` (for `k ≠ 0`) and `T (k + 1)`, with
`T k = ∑_{k ≤ j < N} d j`. -/
private theorem sum_mul_sum_range_add (N : ℕ) (d b : ℕ → ℝ) :
    ∑ j ∈ range N, d j * ∑ s ∈ range j, (b (s + 1) + b s) =
      ∑ k ∈ range N, ((if k = 0 then 0 else ∑ j ∈ range N, if k ≤ j then d j else 0) +
        ∑ j ∈ range N, if k + 1 ≤ j then d j else 0) * b k := by
  simp only [sum_add_distrib, mul_add, add_mul, sum_mul_sum_range_swap]
  congr 1
  have hN : (∑ j ∈ range N, if N ≤ j then d j else 0) = 0 :=
    sum_eq_zero fun j hj ↦ by
      rw [mem_range] at hj
      simp only [show ¬N ≤ j by omega, ite_false]
  have h₁ := sum_range_succ' (fun k ↦ (if k = 0 then 0 else
    ∑ j ∈ range N, if k ≤ j then d j else 0) * b k) N
  have h₂ := sum_range_succ (fun k ↦ (if k = 0 then 0 else
    ∑ j ∈ range N, if k ≤ j then d j else 0) * b k) N
  simp only [hN, ite_self, zero_mul, add_zero, Nat.add_one_ne_zero, ↓reduceIte] at h₁ h₂
  rw [← h₁, h₂]

/-- The polar `cos θ / sin θ` transform has even cosine coefficients equal to adjacent angular
tails: at `k = 0` only tail 1 contributes; at `1 ≤ k ≤ L`, tails `k` and `k+1` contribute.
Each tail uses `2*j * conversionNumerator L l j / 2^(4*L)`. -/
theorem gradientThetaPol_divSinModes_mulModes (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    gradientThetaPol L l (divSinModes (mulModes 0 1 B)) = ∑ k : Fin (L + 1),
      ((if (k : ℕ) = 0 then 0 else gradientConversionTail L l k) +
        gradientConversionTail L l (k + 1)) * B 0 (2 * k) := by
  have hT : ∀ k, gradientConversionTail L l k = ∑ j ∈ range (L + 1), if k ≤ j then
      2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) else 0 := fun k ↦
    Fin.sum_univ_eq_sum_range (fun j ↦ if k ≤ j then
      2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) else 0) (L + 1)
  simp only [gradientThetaPol, divSinModes_mulModes_even, hT]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (conversionNumerator L l j : ℝ) / 2 ^ (4 * L) *
      (2 * (j : ℝ) * ∑ s ∈ range j, (B 0 (2 * (s + 1)) + B 0 (2 * s)))) (L + 1),
    Fin.sum_univ_eq_sum_range (fun k ↦ ((if k = 0 then 0 else ∑ j ∈ range (L + 1), if k ≤ j then
      2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) else 0) +
      ∑ j ∈ range (L + 1), if k + 1 ≤ j then
      2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L)) else 0) * B 0 (2 * k)) (L + 1),
    ← sum_mul_sum_range_add]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `l < L`, the swirl derivative minus its `cos θ / sin θ` term has odd cosine coefficient
`(2*l+1)[k=l] - [k≤l] - [k<l]` at frequency `2*k+1`, summed over `k < L`. -/
theorem gradientThetaSw_derivModes_sub (l : Fin L) (B : Fin 2 → ℕ → ℝ) :
    gradientThetaSw l (derivModes B) - gradientThetaSw l (divSinModes (mulModes 0 1 B)) =
      ∑ k : Fin L, (((2 * (l : ℝ) + 1) * if k = l then 1 else 0) -
        (if (k : ℕ) ≤ l then 1 else 0) - (if (k : ℕ) < l then 1 else 0)) * B 0 (2 * k + 1) := by
  have hl := l.isLt
  have hle : ∑ k : Fin L, (if (k : ℕ) ≤ l then (1 : ℝ) else 0) * B 0 (2 * k + 1) =
      ∑ s ∈ range (l + 1), B 0 (2 * s + 1) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (if k ≤ (l : ℕ) then (1 : ℝ) else 0) * B 0 (2 * k + 1)) L]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    omega
  have hlt : ∑ k : Fin L, (if (k : ℕ) < l then (1 : ℝ) else 0) * B 0 (2 * k + 1) =
      ∑ s ∈ range l, B 0 (2 * s + 1) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (if k < (l : ℕ) then (1 : ℝ) else 0) * B 0 (2 * k + 1)) L]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range]
    omega
  have heq : ∑ k : Fin L, ((2 * (l : ℝ) + 1) * if k = l then 1 else 0) * B 0 (2 * k + 1) =
      (2 * (l : ℝ) + 1) * B 0 (2 * l + 1) := by
    simp
  simp only [sub_mul, sum_sub_distrib]
  rw [heq, hle, hlt, gradientThetaSw, gradientThetaSw, derivModes_one,
    divSinModes_mulModes_odd]
  push_cast
  ring

end NavierStokes.SpectralProfile.CompactifiedTrig
