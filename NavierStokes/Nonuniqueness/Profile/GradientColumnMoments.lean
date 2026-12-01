/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientColumnFormulas
public import NavierStokes.Nonuniqueness.Profile.GradientCells
public import NavierStokes.Nonuniqueness.Profile.PolarStencil
public import NavierStokes.Nonuniqueness.Profile.GradientMoments

/-!
# The coefficient moments of the frozen gradient tables as column sums

For the refined arrays, the suffix sums of the radial, polar and swirl coefficient sequences of
an output column are the integer column sequences of `GradientConversion` over powers of two
(`oddSuffix_radialArray`, `oddSuffix_polarArray`, `oddSuffix_swirlArray`,
`oddSuffix_swirlWeights`); the polar case passes through the polar overwrite, the suffix sums of
the stencil (`sum_Ico_stencil_eq`) and the common denominator `polarScale`. A table of the
gradient degrees supported on one block at even radial frequencies has its moment as a sum over
output columns (`moment_eq_radialColumns`, `moment_eq_swirlColumns`), and for the entries of the
gradient tables of the refined candidate the column summands are the integer cells
`gradientCell00`, … (`moment_gradient_zero_zero` and its companions).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open Finset PDE.Analysis PDE.Analysis.TrigPoly2 NavierStokes.SpectralProfile
open CAS.Numerics

variable {M L : ℕ}

/-- At an odd radial and even angular frequency, the radial array is the even-angular
conversion of the corresponding input row. -/
theorem radialArray_two_mul_add_one (a : Fin M → Fin L → ℚ) {m j : ℕ} (hm : m < M)
    (hj : j < L + 1) :
    radialArray a (2 * m + 1) (2 * j) =
      ∑ l : Fin L, a ⟨m, hm⟩ l * evenAngularConversion L l ⟨j, hj⟩ := by
  rw [radialArray, dite_eq_left (show (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 < M ∧
    (2 * j) % 2 = 0 ∧ (2 * j) / 2 < L + 1 by omega)]
  refine sum_congr rfl fun l _ ↦ ?_
  congr 2 <;> apply Fin.ext <;> simp; omega

/-- The radial array vanishes outside its odd-radial, even-angular frequency range. -/
theorem radialArray_eq_zero (a : Fin M → Fin L → ℚ) {k t : ℕ}
    (h : ¬(k % 2 = 1 ∧ k / 2 < M ∧ t % 2 = 0 ∧ t / 2 < L + 1)) : radialArray a k t = 0 := by
  rw [radialArray, dite_eq_right h]

/-- At an odd radial and even angular frequency, the polar array is the even-angular
conversion with the angular derivative factor `2j`. -/
theorem polarArray_two_mul_add_one (a : Fin (M + 1) → Fin L → ℚ) {m j : ℕ} (hm : m < M + 1)
    (hj : j < L + 1) :
    polarArray a (2 * m + 1) (2 * j) =
      ∑ l : Fin L, a ⟨m, hm⟩ l * (2 * (j : ℚ) * evenAngularConversion L l ⟨j, hj⟩) := by
  rw [polarArray, dite_eq_left (show (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 < M + 1 ∧
    (2 * j) % 2 = 0 ∧ (2 * j) / 2 < L + 1 by omega)]
  refine sum_congr rfl fun l _ ↦ ?_
  have e : 2 * j / 2 = j := by omega
  congr 1
  · congr 1
    exact Fin.ext (by simp; omega)
  · simp only [e]

/-- The polar array vanishes outside its odd-radial, even-angular frequency range;
its radial range has `M+1` rows. -/
theorem polarArray_eq_zero (a : Fin (M + 1) → Fin L → ℚ) {k t : ℕ}
    (h : ¬(k % 2 = 1 ∧ k / 2 < M + 1 ∧ t % 2 = 0 ∧ t / 2 < L + 1)) : polarArray a k t = 0 := by
  rw [polarArray, dite_eq_right h]

/-- The odd-radial, odd-angular block of the swirl array is the original input array. -/
theorem swirlArray_two_mul_add_one (a : Fin M → Fin L → ℚ) {m l : ℕ} (hm : m < M)
    (hl : l < L) : swirlArray a (2 * m + 1) (2 * l + 1) = a ⟨m, hm⟩ ⟨l, hl⟩ := by
  rw [swirlArray, dite_eq_left (show (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 < M ∧
    (2 * l + 1) % 2 = 1 ∧ (2 * l + 1) / 2 < L by omega)]
  congr 1 <;> apply Fin.ext <;> simp <;> omega

/-- The swirl array vanishes outside its odd-radial, odd-angular frequency range. -/
theorem swirlArray_eq_zero (a : Fin M → Fin L → ℚ) {k t : ℕ}
    (h : ¬(k % 2 = 1 ∧ k / 2 < M ∧ t % 2 = 1 ∧ t / 2 < L)) : swirlArray a k t = 0 := by
  rw [swirlArray, dite_eq_right h]

/-! ### Suffix sums of the polar stencil -/

/-- The suffix sums of the stencil `3 y_m + m y_(m-1) - (m + 1) y_(m+1)` of a sequence vanishing
from `N` on are `stencilSuffix` of its suffix sums. -/
theorem sum_Ico_stencil_eq {N : ℕ} {y : ℕ → ℚ} (hy : ∀ m, N ≤ m → y m = 0) (n : ℕ) :
    ∑ m ∈ Ico n (N + 1), (3 * y m + m * y (m - 1) - (m + 1) * y (m + 1)) =
      stencilSuffix (fun n ↦ ∑ m ∈ Ico n N, y m) n := by
  set σ : ℕ → ℚ := fun n ↦ ∑ m ∈ Ico n N, y m
  have hσ : ∀ n, σ n = y n + σ (n + 1) := fun n ↦ by
    simp only [σ]
    rcases lt_or_ge n N with h | h
    · rw [Finset.sum_eq_sum_Ico_succ_bot h]
    · rw [hy n h, Ico_eq_empty_of_le h, Ico_eq_empty_of_le (by omega)]
      simp
  have hzero : ∀ n, N ≤ n → σ n = 0 := fun n hn ↦ by
    simp only [σ]; rw [Ico_eq_empty_of_le hn, sum_empty]
  have key : ∀ t n, n + t = N + 1 → ∑ m ∈ Ico n (N + 1),
      (3 * y m + m * y (m - 1) - (m + 1) * y (m + 1)) = stencilSuffix σ n := by
    intro t
    induction t with
    | zero =>
      intro n hn
      rw [show n = N + 1 by omega, Ico_self, sum_empty, stencilSuffix, hzero _ (by omega),
        hzero _ (by omega), hzero _ (by omega)]
      ring
    | succ t ih =>
      intro n hn
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), ih (n + 1) (by omega)]
      simp only [stencilSuffix]
      have e1 := hσ n
      have e2 := hσ (n + 1)
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.zero_sub, Nat.cast_one,
          one_mul] at e1 e2 ⊢
        linear_combination (-3 : ℚ) * e1 + e2
      · have e3 : σ (n - 1) = y (n - 1) + σ n := by
          rw [hσ (n - 1), show n - 1 + 1 = n by omega]
        rw [show n + 1 - 1 = n by omega]
        push_cast
        linear_combination (-(n : ℚ)) * e3 + (-3 : ℚ) * e1 + ((n : ℚ) + 1) * e2
  rcases le_or_gt n (N + 1) with hn | hn
  · exact key (N + 1 - n) n (by omega)
  · rw [Ico_eq_empty_of_le hn.le, sum_empty, stencilSuffix, hzero _ (by omega),
      hzero _ (by omega), hzero _ (by omega)]
    ring

/-! ### The refined arrays -/

/-- Each of the `1200 × 150` decoded radial coefficients is its stored integer numerator
divided by `2^136`. -/
theorem refinedRadial_eq (m : Fin 1200) (l : Fin 150) :
    publishedCoefficient refinedRadialWords m l = (refinedRadialNumerator m l : ℚ) / 2 ^ 136 :=
  publishedCoefficient_refinedRadialWords_eq refinedRadialSuffixBlockCheck_all m l

/-- Each of the `1200 × 150` decoded swirl coefficients is its stored integer numerator
divided by `2^136`. -/
theorem refinedSwirl_eq (m : Fin 1200) (l : Fin 150) :
    publishedCoefficient refinedSwirlWords m l = (refinedSwirlNumerator m l : ℚ) / 2 ^ 136 :=
  publishedCoefficient_refinedSwirlWords_eq refinedSwirlSuffixBlockCheck_all m l

/-- The even-angular conversion from 150 input modes to 151 output modes has exact
integer coefficients with denominator `2^600`. -/
theorem evenAngularConversion_eq_radialCoef (l : Fin 150) (j : Fin 151) :
    evenAngularConversion 150 l j = (radialCoef l j : ℚ) / 2 ^ 600 := by
  rw [evenAngularConversion_eq_conversionNumerator, radialCoef_eq l.isLt]

set_option exponentiation.threshold 1000 in
/-- The refined radial array is the integer conversion sum with denominator `2^736`,
combining the `2^136` profile denominator and the `2^600` angular denominator. -/
theorem radialArray_refined {m j : ℕ} (hm : m < 1200) (hj : j ≤ 150) :
    radialArray (publishedCoefficient refinedRadialWords) (2 * m + 1) (2 * j) =
      ∑ l ∈ range 150, (radialCoef l j : ℚ) * refinedRadialNumerator m l / 2 ^ 736 := by
  rw [radialArray_two_mul_add_one _ hm (show j < 150 + 1 by omega),
    ← Fin.sum_univ_eq_sum_range (fun l ↦ (radialCoef l j : ℚ) * refinedRadialNumerator m l /
      2 ^ 736)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [refinedRadial_eq, evenAngularConversion_eq_radialCoef]
  ring

/-- At its supported frequencies, the refined swirl array keeps the profile numerator
and denominator `2^136`. -/
theorem swirlArray_refined {m l : ℕ} (hm : m < 1200) (hl : l < 150) :
    swirlArray (publishedCoefficient refinedSwirlWords) (2 * m + 1) (2 * l + 1) =
      (refinedSwirlNumerator m l : ℚ) / 2 ^ 136 := by
  rw [swirlArray_two_mul_add_one _ hm hl, refinedSwirl_eq]

set_option exponentiation.threshold 1000 in
/-- The odd-radial suffix of an even angular column is the integer column `gradientXi`
with denominator `2^736`. -/
theorem oddSuffix_radialArray {j : ℕ} (hj : j ≤ 150) (n : ℕ) :
    oddSuffix 1200 (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k (2 * j)) n =
      (gradientXi j n : ℚ) / 2 ^ 736 := by
  unfold oddSuffix gradientXi refinedRadialSuffix
  rw [sum_congr rfl fun m hm ↦ radialArray_refined (mem_Ico.mp hm).2 hj]
  push_cast
  rw [sum_div, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum, sum_div]

/-- The odd-radial suffix of a swirl angular column is `gradientChi / 2^136`. -/
theorem oddSuffix_swirlArray {l : ℕ} (hl : l < 150) (n : ℕ) :
    oddSuffix 1200 (fun k ↦ swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) n =
      (gradientChi l n : ℚ) / 2 ^ 136 := by
  unfold oddSuffix gradientChi refinedSwirlSuffix
  rw [sum_congr rfl fun m hm ↦ swirlArray_refined (mem_Ico.mp hm).2 hl]
  push_cast
  rw [sum_div]

/-- Taking an odd-radial suffix commutes with the angular swirl-weight sum; the resulting
integer column is `gradientOmega`, with denominator `2^136`. -/
theorem oddSuffix_swirlWeights {u : ℕ} (n : ℕ) :
    oddSuffix 1200 (fun k ↦ ∑ l ∈ range 150, (swirlWeight u l : ℚ) *
      swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) n =
      (gradientOmega u n : ℚ) / 2 ^ 136 := by
  have h : oddSuffix 1200 (fun k ↦ ∑ l ∈ range 150, (swirlWeight u l : ℚ) *
      swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) n =
      ∑ l ∈ range 150, (swirlWeight u l : ℚ) * oddSuffix 1200
        (fun k ↦ swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) n := by
    unfold oddSuffix
    rw [sum_comm]
    exact sum_congr rfl fun l _ ↦ by rw [mul_sum]
  rw [h, sum_congr rfl fun l hl ↦ by rw [oddSuffix_swirlArray (mem_range.mp hl)], gradientOmega]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun l _ ↦ by rw [gradientChi]; ring

/-- The polar suffix stencil commutes with the coefficient cast from integers to rationals. -/
theorem cast_stencilSuffix (σ : ℕ → ℤ) (k : ℕ) :
    ((stencilSuffix σ k : ℤ) : ℚ) = stencilSuffix (fun n ↦ (σ n : ℚ)) k := by
  simp only [stencilSuffix]
  push_cast
  ring

/-- The polar suffix stencil is linear in a finite rational combination of sequences. -/
theorem stencilSuffix_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (σ : ι → ℕ → ℚ) (k : ℕ) :
    stencilSuffix (fun n ↦ ∑ l ∈ s, c l * σ l n) k = ∑ l ∈ s, c l * stencilSuffix (σ l) k := by
  simp only [stencilSuffix, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- The zero extension of a refined radial column agrees with its integer numerator
divided by `2^136`, including indices beyond the stored 1200 rows. -/
theorem radialExtend_refined (l : Fin 150) (i : ℕ) :
    radialExtend (fun k ↦ publishedCoefficient refinedRadialWords k l) i =
      (refinedRadialNumerator i l : ℚ) / 2 ^ 136 := by
  unfold radialExtend
  split_ifs with h
  · exact refinedRadial_eq ⟨i, h⟩ l
  · rw [refinedRadialNumerator, ite_eq_right h]
    simp

/-- The common polar denominator, formed from the least common multiples of the mode
divisors, is strictly positive. -/
theorem polarScale_pos : 0 < polarScale := by
  have h : ∀ n, 0 < Nat.rec (motive := fun _ ↦ ℕ) 1 (fun l acc ↦ Nat.lcm acc (polarDivisor l)) n :=
    fun n ↦ by
      induction n with
      | zero => exact Nat.one_pos
      | succ n ih => exact Nat.lcm_pos ih (by simp [polarDivisor])
  exact h 150

/-- Each polar conversion weight in the 150-mode range is strictly positive. -/
theorem polarWeight_pos {l : ℕ} (hl : l < 150) : 0 < polarWeight l := by
  have h := polarDivisor_mul_polarWeight hl
  rcases Nat.eq_zero_or_pos (polarWeight l) with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    exact absurd h.symm polarScale_pos.ne'
  · exact h0

set_option exponentiation.threshold 1000 in
/-- The polar overwrite becomes an integer three-term radial stencil followed by the
angular conversion, with factor `-2j` and denominator `polarScale * 2^736`. -/
theorem polarArray_refined {m j : ℕ} (hm : m < 1201) (hj : j ≤ 150) :
    polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m + 1) (2 * j) =
      -(2 * j : ℚ) * ∑ l ∈ range 150, (polarCoef l j : ℚ) *
        (3 * refinedRadialNumerator m l + m * refinedRadialNumerator (m - 1) l -
          (m + 1) * refinedRadialNumerator (m + 1) l) / (polarScale * 2 ^ 736) := by
  rw [polarArray_two_mul_add_one _ hm (show j < 150 + 1 by omega), mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [polarOverwrite_eq, radialExtend_refined, radialExtend_refined, radialExtend_refined,
    evenAngularConversion_eq_radialCoef]
  have hw : (polarScale : ℚ) = (polarDivisor l : ℚ) * polarWeight l := by
    exact_mod_cast (polarDivisor_mul_polarWeight l.isLt).symm
  have hd : (2 * ((2 * ((l : ℕ) : ℚ) + 2) * (2 * ((l : ℕ) : ℚ) + 3))) = (polarDivisor l : ℚ) := by
    simp [polarDivisor]
  have hpos : (polarDivisor l : ℚ) ≠ 0 := by rw [← hd]; positivity
  have hW : (polarWeight l : ℚ) ≠ 0 := by exact_mod_cast (polarWeight_pos l.isLt).ne'
  rw [hd, polarCoef, hw, show (2 : ℚ) ^ 736 = 2 ^ 136 * 2 ^ 600 by rw [← pow_add]]
  push_cast
  field_simp

/-- The suffix of a refined polar column is the polar stencil of `gradientEta`,
with factor `-2j` and denominator `polarScale * 2^736`. -/
theorem oddSuffix_polarArray {j : ℕ} (hj : j ≤ 150) (n : ℕ) :
    oddSuffix 1201 (fun k ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords))
      k (2 * j)) n = -(2 * j : ℚ) * stencilSuffix (gradientEta j) n / (polarScale * 2 ^ 736) := by
  unfold oddSuffix
  rw [sum_congr rfl fun m hm ↦ polarArray_refined (mem_Ico.mp hm).2 hj, ← mul_sum]
  simp only [← sum_div]
  rw [sum_comm, mul_div_assoc]
  congr 2
  have hy : ∀ l, ∀ m, 1200 ≤ m → (refinedRadialNumerator m l : ℚ) = 0 := fun l m hm ↦ by
    rw [refinedRadialNumerator, ite_eq_right (by omega)]; simp
  have hst : ∀ l, ∑ m ∈ Ico n (1200 + 1), (polarCoef l j : ℚ) *
      (3 * refinedRadialNumerator m l + m * refinedRadialNumerator (m - 1) l -
        (m + 1) * refinedRadialNumerator (m + 1) l) =
      polarCoef l j * stencilSuffix (fun n ↦ (refinedRadialSuffix l n : ℚ)) n := fun l ↦ by
    rw [← mul_sum, sum_Ico_stencil_eq (hy l)]
    congr 2
    funext n
    simp [refinedRadialSuffix]
  rw [sum_congr rfl fun l _ ↦ hst l, cast_stencilSuffix]
  have he : (fun n ↦ (gradientEta j n : ℚ)) =
      fun n ↦ ∑ l ∈ range 150, (polarCoef l j : ℚ) * (refinedRadialSuffix l n : ℚ) := by
    funext n
    simp [gradientEta]
  rw [he, stencilSuffix_sum]

/-! ### Moments of single-block tables -/

/-- For a trigonometric polynomial supported in one sine/cosine block, its coefficient
moment is the weighted absolute sum over that block alone. -/
theorem moment_eq_of_block {Nβ Nθ : ℕ} (p : TrigPoly2 Nβ Nθ ℚ) (I₀ J₀ : Fin 2)
    (g : ℕ → ℕ → ℚ) (hp : ∀ I J K t, p.coeffN I J K t = if I = I₀ ∧ J = J₀ then g K t else 0)
    (a b : ℕ) :
    p.moment a b = ∑ K ∈ range (Nβ + 1), ∑ t ∈ range (Nθ + 1),
      |(g K t : ℝ)| * (K : ℝ) ^ a * (t : ℝ) ^ b := by
  rw [moment_eq_sum_range, Fintype.sum_eq_single I₀ fun I hI ↦ by simp [hp, hI],
    Fintype.sum_eq_single J₀ fun J hJ ↦ by simp [hp, hJ]]
  simp [hp]

/-- A sum through index `2n` reduces to its even indices when all odd summands vanish. -/
theorem sum_range_two_mul_add_one_of_odd {h : ℕ → ℝ} (hodd : ∀ i, h (2 * i + 1) = 0) (n : ℕ) :
    ∑ K ∈ range (2 * n + 1), h K = ∑ i ∈ range (n + 1), h (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      hodd, add_zero, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    simp only [sum_range_succ]

/-- A sum through index `2n` reduces to the `n` odd indices when all even summands vanish. -/
theorem sum_range_two_mul_add_one_of_even {h : ℕ → ℝ} (heven : ∀ i, h (2 * i) = 0) (n : ℕ) :
    ∑ t ∈ range (2 * n + 1), h t = ∑ l ∈ range n, h (2 * l + 1) := by
  induction n with
  | zero => simp [heven 0]
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring, heven, add_zero, sum_range_succ]

/-- The moment of a table of the gradient degrees supported on one block, at even radial
frequencies `2i` and angular frequencies `2j ≤ 300`, with coefficients `± F j i / D`. -/
theorem moment_eq_radialColumns (p : TrigPoly2 2404 304 ℚ) (I₀ J₀ : Fin 2) (g : ℕ → ℕ → ℚ)
    (hp : ∀ I J K t, p.coeffN I J K t = if I = I₀ ∧ J = J₀ then g K t else 0)
    (hodd : ∀ i t, g (2 * i + 1) t = 0) (hzero : ∀ i t, t % 2 = 1 ∨ 300 < t → g (2 * i) t = 0)
    (F : ℕ → ℕ → ℤ) (D : ℚ)
    (hval : ∀ i j, j ≤ 150 → |g (2 * i) (2 * j)| = |(F j i : ℚ)| / D) (a b : ℕ) :
    p.moment a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
      ((∑ i ∈ range 1203, (F j i).natAbs * i ^ a : ℕ) : ℝ)) / D := by
  rw [moment_eq_of_block p I₀ J₀ g hp,
    sum_range_two_mul_add_one_of_odd (h := fun K ↦ ∑ t ∈ range (304 + 1),
      |(g K t : ℝ)| * (K : ℝ) ^ a * (t : ℝ) ^ b) (fun i ↦ by simp [hodd]) 1202, sum_comm,
    show 304 + 1 = 2 * 152 + 1 from rfl,
    sum_range_two_mul_add_one_of_odd (h := fun t ↦ ∑ i ∈ range (1202 + 1),
      |(g (2 * i) t : ℝ)| * ((2 * i : ℕ) : ℝ) ^ a * (t : ℝ) ^ b)
      (fun t ↦ sum_eq_zero fun i _ ↦ by rw [hzero i (2 * t + 1) (Or.inl (by omega))]; simp) 152,
    show 152 + 1 = 151 + 2 from rfl, sum_range_add,
    sum_eq_zero (s := range 2) fun x _ ↦ sum_eq_zero fun i _ ↦ by
      rw [hzero i _ (Or.inr (by omega))]; simp, add_zero, sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := hval i j (by have := mem_range.mp hj; omega)
  have h' : |(g (2 * i) (2 * j) : ℝ)| = |(F j i : ℝ)| / D := by
    have := congrArg (fun q : ℚ ↦ (q : ℝ)) h
    push_cast at this
    exact this
  rw [h', show (((F j i).natAbs : ℕ) : ℝ) = |(F j i : ℝ)| by rw [Nat.cast_natAbs, Int.cast_abs]]
  ring

/-- The moment of a table of the gradient degrees supported on one block, at even radial
frequencies `2i` and odd angular frequencies `2l + 1 < 300`, with coefficients
`± c l F l i / D`. -/
theorem moment_eq_swirlColumns (p : TrigPoly2 2404 304 ℚ) (I₀ J₀ : Fin 2) (g : ℕ → ℕ → ℚ)
    (hp : ∀ I J K t, p.coeffN I J K t = if I = I₀ ∧ J = J₀ then g K t else 0)
    (hodd : ∀ i t, g (2 * i + 1) t = 0) (hzero : ∀ i t, t % 2 = 0 ∨ 300 < t → g (2 * i) t = 0)
    (F : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (D : ℚ)
    (hval : ∀ i l, l < 150 → |g (2 * i) (2 * l + 1)| = c l * |(F l i : ℚ)| / D) (a b : ℕ) :
    p.moment a b = (∑ l ∈ range 150, (c l : ℝ) * (2 * l + 1 : ℝ) ^ b * 2 ^ a *
      ((∑ i ∈ range 1203, (F l i).natAbs * i ^ a : ℕ) : ℝ)) / D := by
  rw [moment_eq_of_block p I₀ J₀ g hp,
    sum_range_two_mul_add_one_of_odd (h := fun K ↦ ∑ t ∈ range (304 + 1),
      |(g K t : ℝ)| * (K : ℝ) ^ a * (t : ℝ) ^ b) (fun i ↦ by simp [hodd]) 1202, sum_comm,
    show 304 + 1 = 2 * 152 + 1 from rfl,
    sum_range_two_mul_add_one_of_even (h := fun t ↦ ∑ i ∈ range (1202 + 1),
      |(g (2 * i) t : ℝ)| * ((2 * i : ℕ) : ℝ) ^ a * (t : ℝ) ^ b)
      (fun t ↦ sum_eq_zero fun i _ ↦ by rw [hzero i (2 * t) (Or.inl (by omega))]; simp) 152,
    show 152 = 150 + 2 from rfl, sum_range_add,
    sum_eq_zero (s := range 2) fun x _ ↦ sum_eq_zero fun i _ ↦ by
      rw [hzero i _ (Or.inr (by omega))]; simp, add_zero, sum_div]
  refine sum_congr rfl fun l hl ↦ ?_
  push_cast
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := hval i l (mem_range.mp hl)
  have h' : |(g (2 * i) (2 * l + 1) : ℝ)| = c l * |(F l i : ℝ)| / D := by
    have := congrArg (fun q : ℚ ↦ (q : ℝ)) h
    push_cast at this
    exact this
  rw [h', show (((F l i).natAbs : ℕ) : ℝ) = |(F l i : ℝ)| by rw [Nat.cast_natAbs, Int.cast_abs]]
  ring

/-! ### Linearity of the forms -/

/-- The radial differentiation form on suffix sequences commutes with rational division,
also when the denominator is zero. -/
theorem suffixDiffForm_div (σ : ℕ → ℚ) (d : ℚ) (i : ℕ) :
    suffixDiffForm (fun n ↦ σ n / d) i = suffixDiffForm σ i / d := by
  simp only [suffixDiffForm]; ring

/-- The radial differentiation form commutes with the coefficient cast from integers
to rationals. -/
theorem cast_suffixDiffForm (σ : ℕ → ℤ) (i : ℕ) :
    ((suffixDiffForm σ i : ℤ) : ℚ) = suffixDiffForm (fun n ↦ (σ n : ℚ)) i := by
  simp only [suffixDiffForm]; push_cast; ring

/-- The radial quotient form commutes with the coefficient cast from integers to rationals. -/
theorem cast_suffixQuotForm (σ : ℕ → ℤ) (i : ℕ) :
    ((suffixQuotForm σ i : ℤ) : ℚ) = suffixQuotForm (fun n ↦ (σ n : ℚ)) i := by
  simp only [suffixQuotForm]; split_ifs <;> push_cast <;> ring

/-- The radial differentiation form of the zero suffix sequence vanishes. -/
theorem suffixDiffForm_zero (i : ℕ) : suffixDiffForm (fun _ ↦ (0 : ℚ)) i = 0 := by
  simp [suffixDiffForm]

/-- The radial quotient form of the zero suffix sequence vanishes. -/
theorem suffixQuotForm_zero (i : ℕ) : suffixQuotForm (fun _ ↦ (0 : ℚ)) i = 0 := by
  simp [suffixQuotForm]

/-- Every truncated odd-frequency suffix sum of the zero sequence vanishes. -/
theorem oddSuffix_zero (N n : ℕ) : oddSuffix N (fun _ ↦ 0) n = 0 := by
  simp [oddSuffix]

/-- The truncated odd-frequency suffix sum preserves rational linear combinations. -/
theorem oddSuffix_linear (N : ℕ) (c d : ℚ) (f g : ℕ → ℚ) (n : ℕ) :
    oddSuffix N (fun k ↦ c * f k + d * g k) n = c * oddSuffix N f n + d * oddSuffix N g n := by
  simp only [oddSuffix, sum_add_distrib, mul_sum]

/-- Extending the odd-frequency cutoff by one leaves the suffix sums unchanged when
the newly included coefficient vanishes. -/
theorem oddSuffix_succ_of_zero {N : ℕ} {f : ℕ → ℚ} (h : f (2 * N + 1) = 0) (n : ℕ) :
    oddSuffix (N + 1) f n = oddSuffix N f n := by
  unfold oddSuffix
  rcases le_or_gt n N with hn | hn
  · rw [Finset.sum_Ico_succ_top hn, h, add_zero]
  · rw [Ico_eq_empty_of_le (by omega), Ico_eq_empty_of_le (by omega)]

/-- The truncated odd-frequency suffix sum commutes with a finite rational combination
of coefficient sequences. -/
theorem oddSuffix_sum {ι : Type*} (N : ℕ) (s : Finset ι) (c : ι → ℚ) (f : ι → ℕ → ℚ) (n : ℕ) :
    oddSuffix N (fun k ↦ ∑ x ∈ s, c x * f x k) n = ∑ x ∈ s, c x * oddSuffix N (f x) n := by
  simp only [oddSuffix, mul_sum]
  exact sum_comm

/-- An integer suffix column with a rational scale can be differentiated by applying
the integer suffix form first and retaining the same scale. -/
theorem suffixDiffForm_mul_div (c D : ℚ) (τ : ℕ → ℤ) (i : ℕ) :
    suffixDiffForm (fun n ↦ c * (τ n : ℚ) / D) i = c * ((suffixDiffForm τ i : ℤ) : ℚ) / D := by
  rw [cast_suffixDiffForm]; simp only [suffixDiffForm]; ring

/-- An integer suffix column with a rational scale can pass through the quotient form
by applying the integer suffix form first and retaining the same scale. -/
theorem suffixQuotForm_mul_div (c D : ℚ) (τ : ℕ → ℤ) (i : ℕ) :
    suffixQuotForm (fun n ↦ c * (τ n : ℚ) / D) i = c * ((suffixQuotForm τ i : ℤ) : ℚ) / D := by
  rw [cast_suffixQuotForm]; simp only [suffixQuotForm]; split_ifs <;> ring

/-! ### The velocity tables of the refined candidate -/

/-- The radial component of the refined velocity table is the radial table of the
decoded refined radial coefficients. -/
theorem refinedVelocity_zero :
    refinedVelocityTable 0 = radialTable (publishedCoefficient refinedRadialWords) := by
  simp only [refinedVelocityTable, Matrix.cons_val_zero]

/-- The polar component of the refined velocity table uses the polar overwrite of the
decoded refined radial coefficients. -/
theorem refinedVelocity_one :
    refinedVelocityTable 1 =
      polarTable (polarOverwrite (publishedCoefficient refinedRadialWords)) := by
  simp only [refinedVelocityTable, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- The swirl component of the refined velocity table is the swirl table of the decoded
refined swirl coefficients. -/
theorem refinedVelocity_two :
    refinedVelocityTable 2 = swirlTable (publishedCoefficient refinedSwirlWords) := by
  simp only [refinedVelocityTable, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The refined radial velocity has coefficients only in block `(1, 0)`, where they
are given by `radialArray`. -/
theorem refinedVelocity_zero_coeffN (I J : Fin 2) (k t : ℕ) :
    (refinedVelocityTable 0).coeffN I J k t =
      if I = 1 ∧ J = 0 then radialArray (publishedCoefficient refinedRadialWords) k t else 0 := by
  rw [refinedVelocity_zero, radialTable_coeffN]

/-- The refined polar velocity has coefficients only in block `(1, 1)`, where they
are given by the overwritten `polarArray`. -/
theorem refinedVelocity_one_coeffN (I J : Fin 2) (k t : ℕ) :
    (refinedVelocityTable 1).coeffN I J k t =
      if I = 1 ∧ J = 1 then
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t else 0 := by
  rw [refinedVelocity_one, polarTable_coeffN]

/-- The refined swirl velocity has coefficients only in block `(1, 1)`, where they
are given by `swirlArray`. -/
theorem refinedVelocity_two_coeffN (I J : Fin 2) (k t : ℕ) :
    (refinedVelocityTable 2).coeffN I J k t =
      if I = 1 ∧ J = 1 then swirlArray (publishedCoefficient refinedSwirlWords) k t else 0 := by
  rw [refinedVelocity_two, swirlTable_coeffN]

/-! ### The entry `(0, 0)` -/

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(0, 0)` at scale 22 is the exact
weighted sum of `gradientCell00` over 151 angular columns and 1203 radial indices,
with denominator `88 * 2^736`. This holds at every derivative order. -/
theorem moment_gradient_zero_zero (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 0 0 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell00 j i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((88 * 2 ^ 736 : ℚ) : ℝ) := by
  have hf : ∀ t m, radialArray (publishedCoefficient refinedRadialWords) (2 * m) t = 0 :=
    fun t m ↦ radialArray_eq_zero _ (by omega)
  have hN : ∀ t m, 1200 ≤ m →
      radialArray (publishedCoefficient refinedRadialWords) (2 * m + 1) t = 0 := fun t m hm ↦
    radialArray_eq_zero _ (by omega)
  have hp := gradient_zero_zero_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun J k t ↦ by rw [refinedVelocity_zero_coeffN]; simp)
    (fun k t ↦ by rw [refinedVelocity_zero_coeffN]; simp)
  simp only [refinedVelocity_zero_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have heven : ∀ i t, 1 / 22 * cosShift 1 (cosShift 1 (diffShift fun k ↦
      radialArray (publishedCoefficient refinedRadialWords) k t)) (2 * i) =
      suffixDiffForm (oddSuffix 1200 fun k ↦
        radialArray (publishedCoefficient refinedRadialWords) k t) i / 88 := fun i t ↦ by
    rw [cosShift_cosShift_diffShift_two_mul (hN t)]
    ring
  apply moment_eq_radialColumns _ 0 0 _ hp
  · intro i t
    rw [cosShift_cosShift_diffShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, show (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k t) =
      fun _ ↦ 0 from funext fun k ↦ radialArray_eq_zero _ (by omega),
      show oddSuffix 1200 (fun _ ↦ 0) = fun _ ↦ 0 from funext (oddSuffix_zero 1200),
      suffixDiffForm_zero, zero_div]
  · intro i j hj
    rw [heven, funext (oddSuffix_radialArray hj), suffixDiffForm_div, gradientCell00,
      cast_suffixDiffForm, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 736),
      abs_of_pos (by norm_num : (0 : ℚ) < 88)]
    ring

/-! ### Radial and polar sequences -/

/-- An angular column of the refined radial array is zero at odd frequencies and
beyond frequency 300. -/
theorem radial_outside {t : ℕ} (ht : t % 2 = 1 ∨ 300 < t) :
    (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k t) = fun _ ↦ 0 :=
  funext fun _ ↦ radialArray_eq_zero _ (by omega)

/-- An angular column of the refined polar array is zero at odd frequencies and
beyond frequency 300. -/
theorem polar_outside {t : ℕ} (ht : t % 2 = 1 ∨ 300 < t) :
    (fun k ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) =
      fun _ ↦ 0 :=
  funext fun _ ↦ polarArray_eq_zero _ (by omega)

/-- The radial suffix formula remains valid with cutoff 1201: the added profile row
is zero, so the numerator is still `gradientXi`. -/
theorem oddSuffix_radial_1201 {j : ℕ} (hj : j ≤ 150) (n : ℕ) :
    oddSuffix 1201 (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k (2 * j)) n =
      (gradientXi j n : ℚ) / 2 ^ 736 := by
  rw [show (1201 : ℕ) = 1200 + 1 from rfl, oddSuffix_succ_of_zero (N := 1200)
    (f := fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k (2 * j))
    (radialArray_eq_zero _ (by omega)), oddSuffix_radialArray hj]

/-- The common polar denominator remains strictly positive after casting to the rationals. -/
theorem polarScale_cast_pos : (0 : ℚ) < polarScale := by exact_mod_cast polarScale_pos

/-! ### The entry `(1, 0)` -/

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(1, 0)` at scale 22 is the exact
weighted sum of `gradientCell10` over 151 angular columns and 1203 radial indices,
with denominator `88 * polarScale * 2^736`. This holds at every derivative order. -/
theorem moment_gradient_one_zero (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 1 0 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell10 j i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((88 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  have hp := gradient_one_zero_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun J k t ↦ by rw [refinedVelocity_one_coeffN]; simp)
    (fun k t ↦ by rw [refinedVelocity_one_coeffN]; simp)
  simp only [refinedVelocity_one_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have hf : ∀ t m,
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m) t = 0 :=
    fun t m ↦ polarArray_eq_zero _ (by omega)
  have hN : ∀ t m, 1201 ≤ m →
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m + 1) t = 0 :=
    fun t m hm ↦ polarArray_eq_zero _ (by omega)
  have heven : ∀ i t, 1 / 22 * cosShift 1 (cosShift 1 (diffShift fun k ↦
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t)) (2 * i) =
      suffixDiffForm (oddSuffix 1201 fun k ↦
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) i / 88 :=
    fun i t ↦ by rw [cosShift_cosShift_diffShift_two_mul (hN t)]; ring
  apply moment_eq_radialColumns _ 0 1 _ hp
  · intro i t
    rw [cosShift_cosShift_diffShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, polar_outside ht, show oddSuffix 1201 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1201), suffixDiffForm_zero, zero_div]
  · intro i j hj
    rw [heven, funext (oddSuffix_polarArray hj), suffixDiffForm_mul_div]
    have hΛ := polarScale_cast_pos
    have e : -(2 * j : ℚ) * ((suffixDiffForm (stencilSuffix (gradientEta j)) i : ℤ) : ℚ) /
        (polarScale * 2 ^ 736) / 88 =
        -((gradientCell10 j i : ℤ) : ℚ) / (88 * polarScale * 2 ^ 736) := by
      rw [gradientCell10]; push_cast; field_simp
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℚ) < 88 * polarScale * 2 ^ 736)]

/-! ### The entry `(0, 1)` -/

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(0, 1)` at scale 22 is the exact
weighted sum of `gradientCell01` over 151 angular columns and 1203 radial indices,
with denominator `44 * polarScale * 2^736`. This holds at every derivative order. -/
theorem moment_gradient_zero_one (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 0 1 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell01 j i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  have hp := gradient_zero_one_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun k t ↦ by rw [refinedVelocity_zero_coeffN]; simp)
    (fun k t ↦ by rw [refinedVelocity_one_coeffN]; simp)
  simp only [refinedVelocity_zero_coeffN, refinedVelocity_one_coeffN, Fin.isValue, and_self,
    ↓reduceIte] at hp
  have hf : ∀ (t : ℕ) m,
      -(t : ℚ) * radialArray (publishedCoefficient refinedRadialWords) (2 * m) t -
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m) t = 0 :=
    fun t m ↦ by rw [radialArray_eq_zero _ (by omega), polarArray_eq_zero _ (by omega)]; ring
  have hN : ∀ (t : ℕ) m, 1201 ≤ m →
      -(t : ℚ) * radialArray (publishedCoefficient refinedRadialWords) (2 * m + 1) t -
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m + 1) t = 0 :=
    fun t m hm ↦ by rw [radialArray_eq_zero _ (by omega), polarArray_eq_zero _ (by omega)]; ring
  have heven : ∀ i (t : ℕ), 1 / 22 * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1) fun k ↦
      -(t : ℚ) * radialArray (publishedCoefficient refinedRadialWords) k t -
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t)) (2 * i) =
      suffixQuotForm (oddSuffix 1201 fun k ↦
        -(t : ℚ) * radialArray (publishedCoefficient refinedRadialWords) k t -
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  have hsplit : ∀ t : ℕ, (oddSuffix 1201 fun k ↦
      -(t : ℚ) * radialArray (publishedCoefficient refinedRadialWords) k t -
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) =
      fun n ↦ -(t : ℚ) * oddSuffix 1201 (fun k ↦
        radialArray (publishedCoefficient refinedRadialWords) k t) n + (-1) * oddSuffix 1201
          (fun k ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) n :=
    fun t ↦ funext fun n ↦ by rw [← oddSuffix_linear]; congr 1; funext k; ring
  apply moment_eq_radialColumns _ 0 1 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, hsplit, radial_outside ht, polar_outside ht,
      show oddSuffix 1201 (fun _ ↦ 0) = fun _ ↦ 0 from funext (oddSuffix_zero 1201)]
    simp [suffixQuotForm]
  · intro i j hj
    have hΛ := polarScale_cast_pos
    have e : (fun n ↦ -((2 * j : ℕ) : ℚ) * oddSuffix 1201 (fun k ↦
        radialArray (publishedCoefficient refinedRadialWords) k (2 * j)) n + (-1) * oddSuffix 1201
          (fun k ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k
            (2 * j)) n) = fun n ↦ -(2 * j : ℚ) * ((polarScale * gradientXi j n -
              stencilSuffix (gradientEta j) n : ℤ) : ℚ) / (polarScale * 2 ^ 736) :=
      funext fun n ↦ by
        rw [oddSuffix_radial_1201 hj, oddSuffix_polarArray hj]; push_cast; field_simp; ring
    rw [heven, hsplit, e, suffixQuotForm_mul_div]
    have e2 : -(2 * j : ℚ) * ((suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi j n -
        stencilSuffix (gradientEta j) n) i : ℤ) : ℚ) / (polarScale * 2 ^ 736) / 44 =
        -((gradientCell01 j i : ℤ) : ℚ) / (44 * polarScale * 2 ^ 736) := by
      rw [gradientCell01]
      set X := suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi j n -
        stencilSuffix (gradientEta j) n) i
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      field_simp
    rw [e2, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℚ) < 44 * polarScale * 2 ^ 736)]

/-! ### The entry `(1, 1)` -/

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(1, 1)` at scale 22 is the exact
weighted sum of `gradientCell11` over 151 angular columns and 1203 radial indices,
with denominator `44 * polarScale * 2^736`. This holds at every derivative order. -/
theorem moment_gradient_one_one (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 1 1 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell11 j i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  have hp := gradient_one_one_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun k t ↦ by rw [refinedVelocity_zero_coeffN]; simp)
    (fun k t ↦ by rw [refinedVelocity_one_coeffN]; simp)
  simp only [refinedVelocity_zero_coeffN, refinedVelocity_one_coeffN, Fin.isValue, and_self,
    ↓reduceIte] at hp
  have hf : ∀ (t : ℕ) m,
      (t : ℚ) * polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m) t +
        radialArray (publishedCoefficient refinedRadialWords) (2 * m) t = 0 :=
    fun t m ↦ by rw [radialArray_eq_zero _ (by omega), polarArray_eq_zero _ (by omega)]; ring
  have hN : ∀ (t : ℕ) m, 1201 ≤ m → (t : ℚ) *
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m + 1) t +
        radialArray (publishedCoefficient refinedRadialWords) (2 * m + 1) t = 0 :=
    fun t m hm ↦ by rw [radialArray_eq_zero _ (by omega), polarArray_eq_zero _ (by omega)]; ring
  have heven : ∀ i (t : ℕ), 1 / 22 * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1) fun k ↦
      (t : ℚ) * polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t +
        radialArray (publishedCoefficient refinedRadialWords) k t)) (2 * i) =
      suffixQuotForm (oddSuffix 1201 fun k ↦
        (t : ℚ) * polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t +
          radialArray (publishedCoefficient refinedRadialWords) k t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  have hsplit : ∀ t : ℕ, (oddSuffix 1201 fun k ↦
      (t : ℚ) * polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t +
        radialArray (publishedCoefficient refinedRadialWords) k t) =
      fun n ↦ (t : ℚ) * oddSuffix 1201 (fun k ↦
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k t) n +
          1 * oddSuffix 1201 (fun k ↦
            radialArray (publishedCoefficient refinedRadialWords) k t) n :=
    fun t ↦ funext fun n ↦ by rw [← oddSuffix_linear]; congr 1; funext k; ring
  apply moment_eq_radialColumns _ 0 0 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, hsplit, radial_outside ht, polar_outside ht,
      show oddSuffix 1201 (fun _ ↦ 0) = fun _ ↦ 0 from funext (oddSuffix_zero 1201)]
    simp [suffixQuotForm]
  · intro i j hj
    have hΛ := polarScale_cast_pos
    have e : (fun n ↦ ((2 * j : ℕ) : ℚ) * oddSuffix 1201 (fun k ↦
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k (2 * j)) n +
          1 * oddSuffix 1201 (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k
            (2 * j)) n) = fun n ↦ 1 * ((polarScale * gradientXi j n -
              4 * j ^ 2 * stencilSuffix (gradientEta j) n : ℤ) : ℚ) / (polarScale * 2 ^ 736) :=
      funext fun n ↦ by
        rw [oddSuffix_radial_1201 hj, oddSuffix_polarArray hj]; push_cast; field_simp; ring
    rw [heven, hsplit, e, suffixQuotForm_mul_div]
    have e2 : 1 * ((suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi j n -
        4 * j ^ 2 * stencilSuffix (gradientEta j) n) i : ℤ) : ℚ) / (polarScale * 2 ^ 736) / 44 =
        ((gradientCell11 j i : ℤ) : ℚ) / (44 * polarScale * 2 ^ 736) := by
      rw [gradientCell11]
      set X := suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi j n -
        4 * j ^ 2 * stencilSuffix (gradientEta j) n) i
      field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 44 * polarScale * 2 ^ 736)]

/-! ### The entry `(2, 2)` -/

/-- The weight `c'(u, j) = [1 ≤ u ≤ j] + [u < j]` of the polar part of the entry `(2, 2)`. -/
def polarEntryWeight (u j : ℕ) : ℕ := (if 1 ≤ u ∧ u ≤ j then 1 else 0) + (if u < j then 1 else 0)

/-- The polar angular quotient followed by multiplication by `cos θ` has even-frequency
columns given by the integer weights `polarEntryWeight`. -/
theorem polar_theta_even (k u : ℕ) :
    cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u' l : ℚ) *
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) (2 * u) =
      ∑ j ∈ range 151, (polarEntryWeight u j : ℚ) *
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k (2 * j) :=
  cosShift_quotShift_polar (L := 150) (Mθ := 2 * 150)
    (g := fun l ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l)
    (fun m ↦ polarArray_eq_zero _ (by omega)) (fun j hj ↦ polarArray_eq_zero _ (by omega))
    le_rfl u

/-- The polar angular quotient followed by multiplication by `cos θ` has no
odd-frequency coefficients. -/
theorem polar_theta_odd (k u : ℕ) :
    cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u' l : ℚ) *
      polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) (2 * u + 1) = 0 :=
  cosShift_quotShift_two_mul_add_one_even (Mθ := 2 * 150)
    (g := fun l ↦ polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l)
    (fun m ↦ polarArray_eq_zero _ (by omega)) u

/-- The integer column `gradientZeta` is the weighted sum of the polar suffix columns,
with weights `polarEntryWeight u j * 2j`. -/
theorem cast_gradientZeta {u : ℕ} (hu : u ≤ 150) (n : ℕ) :
    (gradientZeta u n : ℚ) = ∑ j ∈ range 151, (polarEntryWeight u j : ℚ) * (2 * j) *
      (gradientEta j n : ℚ) := by
  simp only [gradientZeta, gradientEta]
  push_cast
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [polarSuffixCoef_eq (mem_range.mp hl) hu]
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun j _ ↦ by simp only [polarEntryWeight]; push_cast; ring

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(2, 2)` at scale 22 is the exact
weighted sum of `gradientCell22` over 151 angular columns and 1203 radial indices,
with denominator `44 * polarScale * 2^736`. This holds at every derivative order. -/
theorem moment_gradient_two_two (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 2 2 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ j ∈ range 151, (2 * j : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell22 j i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * polarScale * 2 ^ 736 : ℚ) : ℝ) := by
  have hp := gradient_two_two_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k t ↦ by rw [refinedVelocity_zero_coeffN]; simp)
  simp only [refinedVelocity_zero_coeffN, refinedVelocity_one_coeffN, Fin.isValue, and_self,
    ↓reduceIte] at hp
  have hpolar0 : ∀ k, (∀ l, polarArray (polarOverwrite (publishedCoefficient refinedRadialWords))
      k l = 0) → ∀ t, cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1),
        (trigQuotientWeight u l : ℚ) *
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) t = 0 :=
    fun k hk t ↦ by simp only [hk, mul_zero, sum_const_zero, cosShift_zero]
  have hf : ∀ (t : ℕ) m, radialArray (publishedCoefficient refinedRadialWords) (2 * m) t +
      cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m) l) t = 0 :=
    fun t m ↦ by
      rw [radialArray_eq_zero _ (by omega), hpolar0 _ (fun l ↦ polarArray_eq_zero _ (by omega)),
        add_zero]
  have hN : ∀ (t : ℕ) m, 1201 ≤ m →
      radialArray (publishedCoefficient refinedRadialWords) (2 * m + 1) t +
      cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) (2 * m + 1) l) t =
        0 :=
    fun t m hm ↦ by
      rw [radialArray_eq_zero _ (by omega), hpolar0 _ (fun l ↦ polarArray_eq_zero _ (by omega)),
        add_zero]
  have heven : ∀ i (t : ℕ), 1 / 22 * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1) fun k ↦
      radialArray (publishedCoefficient refinedRadialWords) k t +
      cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) t)) (2 * i) =
      suffixQuotForm (oddSuffix 1201 fun k ↦
        radialArray (publishedCoefficient refinedRadialWords) k t +
        cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  have hinner : ∀ u, (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k (2 * u) +
      cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u' l : ℚ) *
        polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) (2 * u)) =
      fun k ↦ 1 * radialArray (publishedCoefficient refinedRadialWords) k (2 * u) +
        1 * ∑ j ∈ range 151, (polarEntryWeight u j : ℚ) *
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k (2 * j) :=
    fun u ↦ funext fun k ↦ by rw [polar_theta_even]; ring
  apply moment_eq_radialColumns _ 0 0 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    have hz : (fun k ↦ radialArray (publishedCoefficient refinedRadialWords) k t +
        cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k l) t) =
        fun _ ↦ 0 := by
      funext k
      rw [radialArray_eq_zero _ (by omega), zero_add]
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← two_mul, polar_theta_even]
        refine sum_eq_zero fun j hj ↦ ?_
        have := mem_range.mp hj
        rw [polarEntryWeight, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
      · exact polar_theta_odd k u
    rw [heven, hz, show oddSuffix 1201 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1201), suffixQuotForm_zero, zero_div]
  · intro i u hu
    have hΛ := polarScale_cast_pos
    have e : (oddSuffix 1201 fun k ↦ 1 * radialArray (publishedCoefficient refinedRadialWords) k
        (2 * u) + 1 * ∑ j ∈ range 151, (polarEntryWeight u j : ℚ) *
          polarArray (polarOverwrite (publishedCoefficient refinedRadialWords)) k (2 * j)) =
        fun n ↦ 1 * ((polarScale * gradientXi u n - stencilSuffix (gradientZeta u) n : ℤ) : ℚ) /
          (polarScale * 2 ^ 736) := funext fun n ↦ by
      rw [oddSuffix_linear, oddSuffix_sum, oddSuffix_radial_1201 hu,
        sum_congr rfl fun j hj ↦ by rw [oddSuffix_polarArray (by have := mem_range.mp hj; omega)]]
      have hz := cast_stencilSuffix (gradientZeta u) n
      rw [show (fun n ↦ (gradientZeta u n : ℚ)) = fun n ↦ ∑ j ∈ range 151,
        ((polarEntryWeight u j : ℚ) * (2 * j)) * (gradientEta j n : ℚ) from
          funext fun n ↦ by rw [cast_gradientZeta hu]] at hz
      rw [stencilSuffix_sum] at hz
      push_cast
      rw [hz]
      simp only [cast_stencilSuffix]
      set T := ∑ l ∈ range 151, (polarEntryWeight u l : ℚ) * (2 * (l : ℚ)) *
        stencilSuffix (fun n ↦ (gradientEta l n : ℚ)) n
      have hL : 1 * ∑ j ∈ range 151, (polarEntryWeight u j : ℚ) * (-(2 * (j : ℚ)) *
          stencilSuffix (fun n ↦ (gradientEta j n : ℚ)) n / ((polarScale : ℚ) * 2 ^ 736)) =
          -T / ((polarScale : ℚ) * 2 ^ 736) := by
        rw [one_mul, neg_div, sum_div, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ ↦ by ring
      rw [hL]
      field_simp
      ring
    rw [heven, hinner, e, suffixQuotForm_mul_div]
    have e2 : 1 * ((suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi u n -
        stencilSuffix (gradientZeta u) n) i : ℤ) : ℚ) / (polarScale * 2 ^ 736) / 44 =
        ((gradientCell22 u i : ℤ) : ℚ) / (44 * polarScale * 2 ^ 736) := by
      rw [gradientCell22]
      set X := suffixQuotForm (fun n ↦ (polarScale : ℤ) * gradientXi u n -
        stencilSuffix (gradientZeta u) n) i
      field_simp
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 44 * polarScale * 2 ^ 736)]

/-! ### The swirl entries -/

/-- An angular column of the refined swirl array is zero at even frequencies and
beyond frequency 300. -/
theorem swirl_outside {t : ℕ} (ht : t % 2 = 0 ∨ 300 < t) :
    (fun k ↦ swirlArray (publishedCoefficient refinedSwirlWords) k t) = fun _ ↦ 0 :=
  funext fun _ ↦ swirlArray_eq_zero _ (by omega)

/-- As a whole sequence, each swirl suffix column is `gradientChi / 2^136`; the unit
factor matches the scaled-column interface. -/
theorem oddSuffix_swirl_div {l : ℕ} (hl : l < 150) :
    oddSuffix 1200 (fun k ↦ swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) =
      fun n ↦ 1 * (gradientChi l n : ℚ) / 2 ^ 136 :=
  funext fun n ↦ by rw [oddSuffix_swirlArray hl, one_mul]

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(2, 0)` at scale 22 is the exact
weighted sum of `gradientCell20` over 150 angular columns and 1203 radial indices,
with denominator `88 * 2^136`. This holds at every derivative order. -/
theorem moment_gradient_two_zero (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 2 0 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ l ∈ range 150, ((1 : ℕ) : ℝ) * (2 * l + 1 : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell20 l i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((88 * 2 ^ 136 : ℚ) : ℝ) := by
  have hp := gradient_two_zero_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun J k t ↦ by rw [refinedVelocity_two_coeffN]; simp)
    (fun k t ↦ by rw [refinedVelocity_two_coeffN]; simp)
  simp only [refinedVelocity_two_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have hf : ∀ t m, swirlArray (publishedCoefficient refinedSwirlWords) (2 * m) t = 0 :=
    fun t m ↦ swirlArray_eq_zero _ (by omega)
  have hN : ∀ t m, 1200 ≤ m →
      swirlArray (publishedCoefficient refinedSwirlWords) (2 * m + 1) t = 0 :=
    fun t m hm ↦ swirlArray_eq_zero _ (by omega)
  have heven : ∀ i t, 1 / 22 * cosShift 1 (cosShift 1 (diffShift fun k ↦
      swirlArray (publishedCoefficient refinedSwirlWords) k t)) (2 * i) =
      suffixDiffForm (oddSuffix 1200 fun k ↦
        swirlArray (publishedCoefficient refinedSwirlWords) k t) i / 88 :=
    fun i t ↦ by rw [cosShift_cosShift_diffShift_two_mul (hN t)]; ring
  apply moment_eq_swirlColumns _ 0 1 _ hp
  · intro i t
    rw [cosShift_cosShift_diffShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, swirl_outside ht, show oddSuffix 1200 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1200), suffixDiffForm_zero, zero_div]
  · intro i l hl
    rw [heven, oddSuffix_swirl_div hl, suffixDiffForm_mul_div, gradientCell20, abs_div, abs_div,
      abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 136),
      abs_of_pos (by norm_num : (0 : ℚ) < 88)]
    push_cast
    ring

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(0, 2)` at scale 22 is the exact
weighted sum of `gradientCell02` over 150 angular columns and 1203 radial indices,
with denominator `44 * 2^136`. This holds at every derivative order. -/
theorem moment_gradient_zero_two (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 0 2 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ l ∈ range 150, ((1 : ℕ) : ℝ) * (2 * l + 1 : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell02 l i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  have hp := gradient_zero_two_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun k t ↦ by rw [refinedVelocity_two_coeffN]; simp)
  simp only [refinedVelocity_two_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have hf : ∀ t m, swirlArray (publishedCoefficient refinedSwirlWords) (2 * m) t = 0 :=
    fun t m ↦ swirlArray_eq_zero _ (by omega)
  have hN : ∀ t m, 1200 ≤ m →
      swirlArray (publishedCoefficient refinedSwirlWords) (2 * m + 1) t = 0 :=
    fun t m hm ↦ swirlArray_eq_zero _ (by omega)
  have heven : ∀ i t, -(1 / 22) * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1) fun k ↦
      swirlArray (publishedCoefficient refinedSwirlWords) k t)) (2 * i) =
      -suffixQuotForm (oddSuffix 1200 fun k ↦
        swirlArray (publishedCoefficient refinedSwirlWords) k t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  apply moment_eq_swirlColumns _ 0 1 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, swirl_outside ht, show oddSuffix 1200 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1200), suffixQuotForm_zero, neg_zero, zero_div]
  · intro i l hl
    rw [heven, oddSuffix_swirl_div hl, suffixQuotForm_mul_div, gradientCell02, abs_div, abs_neg,
      abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 136),
      abs_of_pos (by norm_num : (0 : ℚ) < 44)]
    push_cast
    ring

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(2, 1)` at scale 22 is the exact
weighted sum of `gradientCell02` over 150 angular columns and 1203 radial indices,
with denominator `44 * 2^136`. This holds at every derivative order. The `(2, 1)` entry uses
the same integer column as `(0, 2)` with an extra angular frequency factor `2l + 1`. -/
theorem moment_gradient_two_one (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 2 1 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ l ∈ range 150, ((2 * l + 1 : ℕ) : ℝ) * (2 * l + 1 : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell02 l i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  have hp := gradient_two_one_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
    (fun k t ↦ by rw [refinedVelocity_two_coeffN]; simp)
  simp only [refinedVelocity_two_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have hf : ∀ t m, swirlArray (publishedCoefficient refinedSwirlWords) (2 * m) t = 0 :=
    fun t m ↦ swirlArray_eq_zero _ (by omega)
  have hN : ∀ t m, 1200 ≤ m →
      swirlArray (publishedCoefficient refinedSwirlWords) (2 * m + 1) t = 0 :=
    fun t m hm ↦ swirlArray_eq_zero _ (by omega)
  have heven : ∀ i (t : ℕ), 1 / 22 * (t : ℚ) * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1)
      fun k ↦ swirlArray (publishedCoefficient refinedSwirlWords) k t)) (2 * i) =
      (t : ℚ) * suffixQuotForm (oddSuffix 1200 fun k ↦
        swirlArray (publishedCoefficient refinedSwirlWords) k t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  apply moment_eq_swirlColumns _ 0 0 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    rw [heven, swirl_outside ht, show oddSuffix 1200 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1200), suffixQuotForm_zero, mul_zero, zero_div]
  · intro i l hl
    rw [heven, oddSuffix_swirl_div hl, suffixQuotForm_mul_div, gradientCell02, abs_div,
      abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 136),
      abs_of_pos (by norm_num : (0 : ℚ) < 44)]
    push_cast
    rw [abs_of_pos (by positivity : (0 : ℚ) < 2 * l + 1)]
    ring

/-- The swirl angular quotient followed by multiplication by `cos θ` has no
even-frequency coefficients. -/
theorem swirl_theta_even (k u : ℕ) :
    cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u' l : ℚ) *
      swirlArray (publishedCoefficient refinedSwirlWords) k l) (2 * u) = 0 :=
  cosShift_quotShift_two_mul (N' := 2 * 150)
    (f := fun l ↦ swirlArray (publishedCoefficient refinedSwirlWords) k l)
    (fun m ↦ swirlArray_eq_zero _ (by omega)) u

/-- The swirl angular quotient followed by multiplication by `cos θ` has odd-frequency
columns given by the integer weights `swirlWeight`. -/
theorem swirl_theta_odd (k u : ℕ) :
    cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u' l : ℚ) *
      swirlArray (publishedCoefficient refinedSwirlWords) k l) (2 * u + 1) =
      ∑ l ∈ range 150, (swirlWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1) :=
  cosShift_quotShift_swirl (L := 150) (Mθ := 2 * 150)
    (g := fun l ↦ swirlArray (publishedCoefficient refinedSwirlWords) k l)
    (fun m ↦ swirlArray_eq_zero _ (by omega)) (fun m hm ↦ swirlArray_eq_zero _ (by omega))
    (by norm_num) u

set_option exponentiation.threshold 1000 in
/-- The `(a, b)` coefficient moment of gradient entry `(1, 2)` at scale 22 is the exact
weighted sum of `gradientCell12` over 150 angular columns and 1203 radial indices,
with denominator `44 * 2^136`. This holds at every derivative order. -/
theorem moment_gradient_one_two (a b : ℕ) :
    (gradient (22 : ℚ) refinedVelocityTable 1 2 : TrigPoly2 (2 * 1200 + 4) (2 * 150 + 4) ℚ).moment
      a b = (∑ l ∈ range 150, ((1 : ℕ) : ℝ) * (2 * l + 1 : ℝ) ^ b * 2 ^ a *
        ((∑ i ∈ range 1203, (gradientCell12 l i).natAbs * i ^ a : ℕ) : ℝ)) /
          ((44 * 2 ^ 136 : ℚ) : ℝ) := by
  have hp := gradient_one_two_coeffN (Nβ := 2 * 1200 + 4) (Nθ := 2 * 150 + 4) (22 : ℚ)
    refinedVelocityTable (by norm_num) (by norm_num)
  simp only [refinedVelocity_two_coeffN, Fin.isValue, and_self, ↓reduceIte] at hp
  have hzk : ∀ k, (∀ l, swirlArray (publishedCoefficient refinedSwirlWords) k l = 0) → ∀ t,
      cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) k l) t = 0 :=
    fun k hk t ↦ by simp only [hk, mul_zero, sum_const_zero, cosShift_zero]
  have hf : ∀ (t : ℕ) m, cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1),
      (trigQuotientWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) (2 * m) l) t = 0 :=
    fun t m ↦ hzk _ (fun l ↦ swirlArray_eq_zero _ (by omega)) t
  have hN : ∀ (t : ℕ) m, 1200 ≤ m → cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1),
      (trigQuotientWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) (2 * m + 1) l) t = 0 :=
    fun t m hm ↦ hzk _ (fun l ↦ swirlArray_eq_zero _ (by omega)) t
  have heven : ∀ i (t : ℕ), -(1 / 22) * cosShift 1 (cosShift 1 (quotShift (2 * 1200 + 1)
      fun k ↦ cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1), (trigQuotientWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) k l) t)) (2 * i) =
      -suffixQuotForm (oddSuffix 1200 fun k ↦ cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1),
        (trigQuotientWeight u l : ℚ) *
          swirlArray (publishedCoefficient refinedSwirlWords) k l) t) i / 44 :=
    fun i t ↦ by rw [cosShift_cosShift_quotShift_two_mul (hf t) (hN t) (by norm_num)]; ring
  apply moment_eq_swirlColumns _ 0 0 _ hp
  · intro i t
    rw [cosShift_cosShift_quotShift_two_mul_add_one (hf t), mul_zero]
  · intro i t ht
    have hz : (fun k ↦ cosShift 1 (fun u ↦ ∑ l ∈ range (2 * 150 + 1),
        (trigQuotientWeight u l : ℚ) *
          swirlArray (publishedCoefficient refinedSwirlWords) k l) t) = fun _ ↦ 0 := by
      funext k
      rcases Nat.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← two_mul, swirl_theta_even]
      · rw [swirl_theta_odd]
        refine sum_eq_zero fun l hl ↦ ?_
        have := mem_range.mp hl
        rw [swirlWeight, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
    rw [heven, hz, show oddSuffix 1200 (fun _ ↦ 0) = fun _ ↦ 0 from
      funext (oddSuffix_zero 1200), suffixQuotForm_zero, neg_zero, zero_div]
  · intro i u hu
    have hz : (fun k ↦ cosShift 1 (fun u' ↦ ∑ l ∈ range (2 * 150 + 1),
        (trigQuotientWeight u' l : ℚ) *
          swirlArray (publishedCoefficient refinedSwirlWords) k l) (2 * u + 1)) =
        fun k ↦ ∑ l ∈ range 150, (swirlWeight u l : ℚ) *
          swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1) :=
      funext fun k ↦ swirl_theta_odd k u
    have he : (oddSuffix 1200 fun k ↦ ∑ l ∈ range 150, (swirlWeight u l : ℚ) *
        swirlArray (publishedCoefficient refinedSwirlWords) k (2 * l + 1)) =
        fun n ↦ 1 * (gradientOmega u n : ℚ) / 2 ^ 136 :=
      funext fun n ↦ by rw [oddSuffix_swirlWeights, one_mul]
    rw [heven, hz, he, suffixQuotForm_mul_div, gradientCell12, abs_div, abs_neg, abs_div,
      abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ 136),
      abs_of_pos (by norm_num : (0 : ℚ) < 44)]
    push_cast
    ring

end NavierStokes.SpectralProfile.CompactifiedTrig
