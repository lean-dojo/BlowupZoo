/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientOperatorNorm
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ThetaModeForms
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Indicators
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity

/-!
# The gradient tables at the indicator modes

The value of a table at the indicator of a mode is its coefficient there, so the moments of the
gradient tables are sums of these values (`moment_le_of_indicatorModes`). At the indicator of
`cos (K β)` the `β` parts of the gradient factors are the integer weights `radialWeight K m` and
`quotWeight K m`, which vanish for even `K` and, at `K = 2i + 1`, are supported in a window of `m`
around `i` (`sum_radialWeight_mul`) or are cumulative weights with a window of suffix sums. The
angular parts at the indicator of `(j, t)` are the conversion coefficients `κ_{lk} / 2^(4L)` at
`t = 2k` and the swirl identities at `t = 2l + 1`; the swirl quotient by `sin θ` times `cos θ` has
the coefficients `swirlShiftCoeff l k` at `t = 2k + 1`. The nine entries of the gradient tables at
the indicator modes are then weighted sums of the radial, polar and swirl arrays
(`approxEval_gradientTrig_zero_zero_indicator` and the others).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile (conversionNumerator)

variable {M L : ℕ}

/-! ### The `β` weights at the indicator modes -/

/-- Four times the replaced mode `n` at the indicator of `cos (K β)`. -/
def sqWeight (n K : ℕ) : ℕ :=
  (if n + 2 = K then 1 else 0) + 2 * (if n = K then 1 else 0) + (if Nat.dist n 2 = K then 1 else 0)

/-- The weight of the radial-derivative mode `m` at the indicator of `cos (K β)`. -/
def radialWeight (K m : ℕ) : ℕ :=
  (2 * m + 3) * sqWeight (2 * m + 3) K + (2 * m + 1) * sqWeight (2 * m + 1) K

/-- The weight of the quotient mode `m` at the indicator of `cos (K β)`. -/
def quotWeight (K m : ℕ) : ℕ := 4 * ∑ i ∈ range (m + 1), sqWeight (2 * i + 1) K

/-- A cosine indicator mode extracts one quarter of the squared-cosine weight. -/
theorem gradientSqMode_indicatorModes (K n : ℕ) :
    gradientSqMode (indicatorModes 0 K) n = (sqWeight n K : ℝ) / 4 := by
  simp only [gradientSqMode, indicatorModes, sqWeight, true_and]
  push_cast
  split_ifs <;> norm_num

/-- The radial branch of the integer-scaled gradient β factor extracts `radialWeight` on a cosine
indicator. -/
theorem gradientBetaPart_indicatorModes_false (K m : ℕ) :
    gradientBetaPart false (indicatorModes 0 K) m = radialWeight K m := by
  simp only [gradientBetaPart, Bool.cond_false, gradientRadialPart, gradientSqMode_indicatorModes,
    radialWeight]
  push_cast
  ring

/-- The quotient branch of the integer-scaled gradient β factor extracts `quotWeight` on a cosine
indicator. -/
theorem gradientBetaPart_indicatorModes_true (K m : ℕ) :
    gradientBetaPart true (indicatorModes 0 K) m = quotWeight K m := by
  simp only [gradientBetaPart, Bool.cond_true, gradientQuotPart, gradientSqMode_indicatorModes,
    quotWeight]
  push_cast
  rw [← sum_div]
  ring

/-- The radial weight at odd frequency `2i + 1` vanishes outside its four neighboring radial
indices. -/
theorem radialWeight_eq_zero {i m : ℕ} (h : m + 2 < i ∨ i + 1 < m) :
    radialWeight (2 * i + 1) m = 0 := by
  have d1 : Nat.dist (2 * m + 3) 2 = 2 * m + 1 := by simp only [Nat.dist]; omega
  have d2 : Nat.dist (2 * m + 1) 2 = if m = 0 then 1 else 2 * m - 1 := by
    simp only [Nat.dist]; split_ifs <;> omega
  have h1 : ¬ 2 * m + 3 + 2 = 2 * i + 1 := by omega
  have h2 : ¬ 2 * m + 3 = 2 * i + 1 := by omega
  have h3 : ¬ 2 * m + 1 = 2 * i + 1 := by omega
  have h5 : ¬ (if m = 0 then 1 else 2 * m - 1) = 2 * i + 1 := by split_ifs <;> omega
  unfold radialWeight sqWeight
  simp only [d1, d2, h1, h2, h3, h5, ite_false, mul_zero, add_zero]

/-- The squared-cosine weight between odd frequencies vanishes when their indices differ by more
than one. -/
theorem sqWeight_odd_eq_zero {i j : ℕ} (h : j + 1 < i ∨ i + 1 < j) :
    sqWeight (2 * j + 1) (2 * i + 1) = 0 := by
  have d : Nat.dist (2 * j + 1) 2 = if j = 0 then 1 else 2 * j - 1 := by
    simp only [Nat.dist]; split_ifs <;> omega
  have h1 : ¬ 2 * j + 1 + 2 = 2 * i + 1 := by omega
  have h2 : ¬ 2 * j + 1 = 2 * i + 1 := by omega
  have h3 : ¬ (if j = 0 then 1 else 2 * j - 1) = 2 * i + 1 := by split_ifs <;> omega
  unfold sqWeight
  simp only [d, h1, h2, h3, ite_false, mul_zero, add_zero]

/-- An odd input frequency has zero squared-cosine weight at every even output frequency. -/
theorem sqWeight_even (n i : ℕ) (hn : n % 2 = 1) : sqWeight n (2 * i) = 0 := by
  have d : Nat.dist n 2 % 2 = 1 := by simp only [Nat.dist]; omega
  have h1 : ¬ n + 2 = 2 * i := by omega
  have h2 : ¬ n = 2 * i := by omega
  have h3 : ¬ Nat.dist n 2 = 2 * i := by omega
  unfold sqWeight
  simp only [h1, h2, h3, ite_false, mul_zero, add_zero]

/-- A sum against the radial weights at `2 i + 1` reduces to the window `i - 2 ≤ m < i + 2`. -/
theorem sum_radialWeight_mul (i n : ℕ) (x : ℕ → ℝ) :
    ∑ m ∈ range n, (radialWeight (2 * i + 1) m : ℝ) * x m =
      ∑ m ∈ Ico (i - 2) (min n (i + 2)), (radialWeight (2 * i + 1) m : ℝ) * x m := by
  symm
  refine sum_subset (fun m hm ↦ ?_) fun m hm hm' ↦ ?_
  · rw [mem_Ico] at hm; rw [mem_range]; omega
  · rw [mem_range] at hm
    rw [mem_Ico] at hm'
    rw [radialWeight_eq_zero (by omega), Nat.cast_zero, zero_mul]

/-- **Abel summation.** A sum against the cumulative weights is a sum against the suffix sums. -/
theorem sum_cumulative_mul (a x : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, (∑ j ∈ range (m + 1), a j) * x m =
      ∑ j ∈ range n, a j * ∑ m ∈ Ico j n, x m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun m ↦ (∑ j ∈ range (m + 1), a j) * x m), ih,
      sum_range_succ (fun j ↦ a j * ∑ m ∈ Ico j (n + 1), x m), Nat.Ico_succ_singleton,
      sum_singleton]
    have e : ∀ j ∈ range n, a j * ∑ m ∈ Ico j (n + 1), x m =
        a j * ∑ m ∈ Ico j n, x m + a j * x n := fun j hj ↦ by
      rw [sum_Ico_succ_top (by have := mem_range.mp hj; omega), mul_add]
    rw [sum_congr rfl e, sum_add_distrib, sum_range_succ, ← sum_mul]
    ring

/-! ### The angular parts at the indicator modes -/

/-- The conversion coefficient `κ_{lk} / 2^(4L)`. -/
def convCoeff (L l k : ℕ) : ℝ := (conversionNumerator L l k : ℝ) / 2 ^ (4 * L)

/-- The coefficient of `cos ((2k + 1) θ)` in `cos θ sin ((2l + 1) θ) / sin θ`. -/
def swirlShiftCoeff (l k : ℕ) : ℝ := (if k ≤ l then 1 else 0) + (if k + 1 ≤ l then 1 else 0)

/-- `1` at the mode `(j₀, f)` of the indicator of `(j, t)`. -/
def modeHit (j j₀ : Fin 2) (f t : ℕ) : ℝ := if j = j₀ ∧ f = t then 1 else 0

/-- A mode indicator extracts the even cosine conversion coefficient of the radial angular
factor. -/
theorem radialPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    radialPart L (indicatorModes j t) l =
      ∑ k ∈ range (L + 1), convCoeff L l k * modeHit j 0 (2 * k) t := by
  rw [radialPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [convCoeff, modeHit, indicatorModes, Int.cast_natCast, Int.cast_one, mul_one]
  congr 1
  simp only [eq_comm (a := j)]

/-- A mode indicator extracts the even sine derivative coefficient with multiplier `-2k`. -/
theorem radialDθPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    radialDθPart L (indicatorModes j t) l =
      ∑ k ∈ range (L + 1), convCoeff L l k * (-(2 * (k : ℝ))) * modeHit j 1 (2 * k) t := by
  rw [radialDθPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [convCoeff, modeHit, indicatorModes, Int.cast_natCast]
  push_cast
  simp only [eq_comm (a := j)]

/-- A mode indicator extracts the even sine conversion coefficient with multiplier `2k`. -/
theorem polarPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    polarPart L (indicatorModes j t) l =
      ∑ k ∈ range (L + 1), convCoeff L l k * (2 * (k : ℝ)) * modeHit j 1 (2 * k) t := by
  rw [polarPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [convCoeff, modeHit, indicatorModes, Int.cast_natCast]
  push_cast
  simp only [eq_comm (a := j)]

/-- A mode indicator extracts the even cosine derivative coefficient with multiplier `4k²`. -/
theorem polarDθPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    polarDθPart L (indicatorModes j t) l =
      ∑ k ∈ range (L + 1), convCoeff L l k * (4 * (k : ℝ) ^ 2) * modeHit j 0 (2 * k) t := by
  rw [polarDθPart_eq_modes]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [convCoeff, modeHit, indicatorModes, Int.cast_natCast]
  push_cast
  simp only [eq_comm (a := j)]

/-- The swirl angular factor has a single sine mode at frequency `2l + 1`. -/
theorem swirlPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    swirlPart (indicatorModes j t) l = modeHit j 1 (2 * l + 1) t := by
  simp only [swirlPart, modeHit, indicatorModes, eq_comm (a := j)]

/-- The swirl θ derivative has a single cosine mode with coefficient `2l + 1`. -/
theorem swirlDθPart_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    swirlDθPart (indicatorModes j t) l = (2 * (l : ℝ) + 1) * modeHit j 0 (2 * l + 1) t := by
  simp only [swirlDθPart, modeHit, indicatorModes, eq_comm (a := j)]

private theorem sum_range_ite_le (n N : ℕ) (h : n ≤ N) (x : ℕ → ℝ) :
    ∑ k ∈ range N, (if k < n then x k else 0) = ∑ k ∈ range n, x k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

/-- The cosine-weighted swirl quotient has the odd cosine coefficients specified by
`swirlShiftCoeff`. -/
theorem swirlDivSinPart_mulModes_indicatorModes (j : Fin 2) (t : ℕ) (l : Fin L) :
    swirlDivSinPart (mulModes 0 1 (indicatorModes j t)) l =
      ∑ k ∈ range (L + 1), swirlShiftCoeff l k * modeHit j 0 (2 * k + 1) t := by
  set I : ℕ → ℝ := fun k ↦ modeHit j 0 (2 * k + 1) t
  have hI : ∀ f, indicatorModes j t 0 f = if j = 0 ∧ f = t then 1 else 0 := fun f ↦ by
    simp only [indicatorModes, eq_comm (a := (0 : Fin 2))]
  have hl := l.isLt
  rw [swirlDivSinPart, sum_range_trigQuotientWeight_odd]
  simp only [mulModes_cos_cos]
  have e0 : (indicatorModes j t 0 (0 + 1) + indicatorModes j t 0 (Nat.dist 1 0)) / 2 = I 0 := by
    simp only [hI, I, modeHit, show Nat.dist 1 0 = 1 from rfl]; ring
  have es : ∀ s, (indicatorModes j t 0 (2 * s + 2 + 1) +
      indicatorModes j t 0 (Nat.dist 1 (2 * s + 2))) / 2 = (I (s + 1) + I s) / 2 := fun s ↦ by
    have : Nat.dist 1 (2 * s + 2) = 2 * s + 1 := by simp only [Nat.dist]; omega
    simp only [hI, I, modeHit, this, show 2 * (s + 1) + 1 = 2 * s + 2 + 1 by ring]
  rw [e0, sum_congr rfl fun s _ ↦ by rw [es]]
  have hsplit : ∑ k ∈ range (L + 1), swirlShiftCoeff l k * I k =
      ∑ k ∈ range (L + 1), (if k < (l : ℕ) + 1 then I k else 0) +
        ∑ k ∈ range (L + 1), (if k < (l : ℕ) then I k else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [swirlShiftCoeff]
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [hsplit, sum_range_ite_le _ _ (by omega), sum_range_ite_le _ _ (by omega), sum_range_succ']
  have e2 : ∀ s : ℕ, 2 * ((I (s + 1) + I s) / 2) = I (s + 1) + I s := fun s ↦ by ring
  simp only [e2, sum_add_distrib]
  ring

/-- A cosine indicator extracts the radial gradient weight divided by eight. -/
theorem gradientRadialPart_indicatorModes (K m : ℕ) :
    gradientRadialPart (indicatorModes 0 K) m = (radialWeight K m : ℝ) / 8 := by
  have := gradientBetaPart_indicatorModes_false K m
  simp only [gradientBetaPart, Bool.cond_false] at this
  linarith

/-- A cosine indicator extracts the quotient gradient weight divided by eight. -/
theorem gradientQuotPart_indicatorModes (K m : ℕ) :
    gradientQuotPart (indicatorModes 0 K) m = (quotWeight K m : ℝ) / 8 := by
  have := gradientBetaPart_indicatorModes_true K m
  simp only [gradientBetaPart, Bool.cond_true] at this
  linarith

/-- A sine β indicator contributes nothing to the radial gradient factor. -/
theorem gradientRadialPart_indicatorModes_one (K m : ℕ) :
    gradientRadialPart (indicatorModes 1 K) m = 0 := by
  simp [gradientRadialPart, gradientSqMode, indicatorModes]

/-- A sine β indicator contributes nothing to the quotient gradient factor. -/
theorem gradientQuotPart_indicatorModes_one (K m : ℕ) :
    gradientQuotPart (indicatorModes 1 K) m = 0 := by
  simp [gradientQuotPart, gradientSqMode, indicatorModes]

/-! ### Moments from values at the indicator modes -/

/-- **Moments from the values at the indicator modes.** If the value of `p` at the indicator of
`(i, K)`, `(j, t)` is `c ∑_{x ∈ S} y K x [j = j₀, f x = t]` for `i = 0` and `0` otherwise, the
moment `(a, b)` is at most `|c| ∑_K ∑_{x ∈ S} |y K x| K^a (f x)^b`. -/
theorem moment_le_of_indicatorModes {Mβ Mθ : ℕ} (p : TrigPoly2 Mβ Mθ ℝ) (j₀ : Fin 2) {ι : Type*}
    (S : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ S, f x ≤ Mθ) (c : ℝ) (y : ℕ → ι → ℝ)
    (hp : ∀ (i j : Fin 2) (K t : ℕ), p.approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then c * ∑ x ∈ S, y K x * modeHit j j₀ (f x) t else 0) (a b : ℕ) :
    p.moment a b ≤ |c| * ∑ K ∈ range (Mβ + 1), ∑ x ∈ S, |y K x| * (K : ℝ) ^ a * (f x : ℝ) ^ b := by
  have hle := moment_le_of_approxEval p j₀
    (fun K t ↦ |c| * ∑ x ∈ S, |y K x| * modeHit j₀ j₀ (f x) t) (fun i j K t h ↦ by
      rw [hp]
      split_ifs with hi
      · subst hi
        have hj : j ≠ j₀ := fun hj ↦ h ⟨rfl, hj⟩
        simp [modeHit, hj]
      · rfl) (fun K t ↦ by
      rw [hp, ite_eq_left rfl, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun x _ ↦ ?_)) (abs_nonneg _)
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ modeHit j₀ j₀ (f x) t by
        unfold modeHit; split_ifs <;> norm_num)]) a b
  refine hle.trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun K _ ↦ ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_eq_single (f x) (fun t _ ht ↦ by simp [modeHit, Ne.symm ht])
    (fun h ↦ absurd (mem_range.mpr (by have := hf x hx; omega)) h)]
  simp only [modeHit, and_self, ite_true, mul_one]
  ring

/-! ### The gradient tables at the indicator modes -/

/-- Exchanging the sums of a separable form against modes. -/
theorem sum_sepSum_modes {n N : ℕ} (c : Fin n → Fin L → ℝ) (w : ℕ → ℝ) (a : Fin L → ℕ → ℝ)
    (δ : ℕ → ℝ) :
    ∑ l : Fin L, (∑ m : Fin n, c m l * w m) * ∑ k ∈ range N, a l k * δ k =
      ∑ k ∈ range N, (∑ m : Fin n, w m * ∑ l : Fin L, c m l * a l k) * δ k := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ by ring

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-- `∑_m w m ∑_l a_{ml} κ_{lk} / 2^(4L)` for the radial array. -/
def radialMoment (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin M, w m * ∑ l : Fin L, B.radial m l * convCoeff L l k

/-- `∑_m w m ∑_l a_{ml} 2k κ_{lk} / 2^(4L)` for the polar array after the overwrite. -/
def polarMoment (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin (M + 1), w m * ∑ l : Fin L, B.overwrittenPolar m l * (convCoeff L l k * (2 * k))

/-- `∑_m w m a_{ml}` for the swirl array. -/
def swirlMoment (w : ℕ → ℝ) (l : Fin L) : ℝ := ∑ m : Fin M, w m * B.swirl m l

private theorem sepSum_indicator_eq {n N : ℕ} (s : ℝ) (c : Fin n → Fin L → ℝ) (wt : ℕ → ℝ)
    (a : Fin L → ℕ → ℝ) (δ : ℕ → ℝ) :
    s⁻¹ * ∑ l : Fin L, (∑ m : Fin n, c m l * (wt m / 8)) * ∑ k ∈ range N, a l k * δ k =
      (8 * s)⁻¹ * ∑ k ∈ range N, (∑ m : Fin n, wt m * ∑ l : Fin L, c m l * a l k) * δ k := by
  rw [sum_sepSum_modes c (fun m ↦ wt m / 8) a δ, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [sum_mul, mul_sum]
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ by ring

private theorem swirlSum_indicator_eq (s : ℝ) (c : Fin M → Fin L → ℝ) (wt : ℕ → ℝ)
    (δ : Fin L → ℝ) :
    s⁻¹ * ∑ l : Fin L, (∑ m : Fin M, c m l * (wt m / 8)) * δ l =
      (8 * s)⁻¹ * ∑ l : Fin L, (∑ m : Fin M, wt m * c m l) * δ l := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [sum_mul, mul_sum]
  exact sum_congr rfl fun m _ ↦ by ring

private theorem i_eq_one {i : Fin 2} (hi : ¬i = 0) : i = 1 := by fin_cases i <;> simp_all

/-- The radial diagonal gradient coefficients are radial-weighted radial moments at even cosine θ
frequencies, divided by `8 * scale`. -/
theorem approxEval_gradientTrig_zero_zero_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 0 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        B.radialMoment (fun m ↦ (radialWeight K m : ℝ)) k * modeHit j 0 (2 * k) t else 0 := by
  rw [approxEval_gradientTrig_zero_zero]
  simp only [radialPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientRadialPart_indicatorModes]
    rw [sepSum_indicator_eq _ B.radial (fun m ↦ (radialWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k)]
    rfl
  · obtain rfl := i_eq_one hi
    simp [gradientRadialPart_indicatorModes_one]

/-- The polar/radial gradient coefficients are radial-weighted polar moments at even sine θ
frequencies, divided by `8 * scale`. -/
theorem approxEval_gradientTrig_one_zero_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 1 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        B.polarMoment (fun m ↦ (radialWeight K m : ℝ)) k * modeHit j 1 (2 * k) t else 0 := by
  rw [approxEval_gradientTrig_one_zero]
  simp only [polarPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientRadialPart_indicatorModes]
    rw [sepSum_indicator_eq _ B.overwrittenPolar (fun m ↦ (radialWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k * (2 * k))]
    rfl
  · obtain rfl := i_eq_one hi
    simp [gradientRadialPart_indicatorModes_one]

/-- The radial/polar gradient coefficients combine quotient-weighted radial and polar moments at
even sine θ frequencies. -/
theorem approxEval_gradientTrig_zero_one_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 0 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        (-(2 * (k : ℝ)) * B.radialMoment (fun m ↦ (quotWeight K m : ℝ)) k -
          B.polarMoment (fun m ↦ (quotWeight K m : ℝ)) k) * modeHit j 1 (2 * k) t else 0 := by
  rw [approxEval_gradientTrig_zero_one]
  simp only [radialDθPart_indicatorModes, polarPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientQuotPart_indicatorModes]
    rw [mul_sub, sepSum_indicator_eq _ B.radial (fun m ↦ (quotWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k * (-(2 * (k : ℝ)))),
      sepSum_indicator_eq _ B.overwrittenPolar (fun m ↦ (quotWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k * (2 * k)), ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [radialMoment, polarMoment, mul_sum, sum_mul, sub_mul]
    congr 1
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    ring
  · obtain rfl := i_eq_one hi
    simp [gradientQuotPart_indicatorModes_one]

/-- The polar diagonal gradient coefficients combine quotient-weighted polar and radial moments at
even cosine θ frequencies. -/
theorem approxEval_gradientTrig_one_one_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 1 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        (2 * (k : ℝ) * B.polarMoment (fun m ↦ (quotWeight K m : ℝ)) k +
          B.radialMoment (fun m ↦ (quotWeight K m : ℝ)) k) * modeHit j 0 (2 * k) t else 0 := by
  rw [approxEval_gradientTrig_one_one]
  simp only [polarDθPart_indicatorModes, radialPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientQuotPart_indicatorModes]
    rw [mul_add, sepSum_indicator_eq _ B.overwrittenPolar (fun m ↦ (quotWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k * (4 * (k : ℝ) ^ 2)),
      sepSum_indicator_eq _ B.radial (fun m ↦ (quotWeight K m : ℝ))
      (fun l k ↦ convCoeff L l k), ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [radialMoment, polarMoment, mul_sum, sum_mul, add_mul]
    congr 1
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun l _ ↦ ?_
    ring
  · obtain rfl := i_eq_one hi
    simp [gradientQuotPart_indicatorModes_one]

/-- The radial/swirl gradient coefficients are negative quotient-weighted swirl moments at odd sine
θ frequencies. -/
theorem approxEval_gradientTrig_zero_two_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 0 2).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        -B.swirlMoment (fun m ↦ (quotWeight K m : ℝ)) l * modeHit j 1 (2 * l + 1) t else 0 := by
  rw [approxEval_gradientTrig_zero_two]
  simp only [swirlPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientQuotPart_indicatorModes]
    rw [swirlSum_indicator_eq _ B.swirl (fun m ↦ (quotWeight K m : ℝ)), ← mul_neg,
      ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [swirlMoment]
    ring
  · obtain rfl := i_eq_one hi
    simp [gradientQuotPart_indicatorModes_one]

/-- The swirl/radial gradient coefficients are radial-weighted swirl moments at odd sine θ
frequencies. -/
theorem approxEval_gradientTrig_two_zero_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 2 0).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        B.swirlMoment (fun m ↦ (radialWeight K m : ℝ)) l * modeHit j 1 (2 * l + 1) t else 0 := by
  rw [approxEval_gradientTrig_two_zero]
  simp only [swirlPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientRadialPart_indicatorModes]
    rw [swirlSum_indicator_eq _ B.swirl (fun m ↦ (radialWeight K m : ℝ))]
    rfl
  · obtain rfl := i_eq_one hi
    simp [gradientRadialPart_indicatorModes_one]

/-- The swirl/polar gradient coefficients are quotient-weighted swirl moments times the odd cosine
frequency. -/
theorem approxEval_gradientTrig_two_one_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 2 1).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ l : Fin L,
        (2 * (l : ℝ) + 1) * B.swirlMoment (fun m ↦ (quotWeight K m : ℝ)) l *
          modeHit j 0 (2 * l + 1) t else 0 := by
  rw [approxEval_gradientTrig_two_one]
  simp only [swirlDθPart_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientQuotPart_indicatorModes]
    rw [swirlSum_indicator_eq _ B.swirl (fun m ↦ (quotWeight K m : ℝ))]
    congr 1
    refine sum_congr rfl fun l _ ↦ ?_
    simp only [swirlMoment]
    ring
  · obtain rfl := i_eq_one hi
    simp [gradientQuotPart_indicatorModes_one]

/-- `∑_m w m ∑_l a_{ml} c_{lk}` for the swirl array against the shifted quotient
coefficients. -/
def swirlShiftMoment (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m : Fin M, w m * ∑ l : Fin L, B.swirl m l * swirlShiftCoeff l k

/-- The polar/swirl gradient coefficients are negative shifted quotient-weighted swirl moments at
odd cosine θ frequencies. -/
theorem approxEval_gradientTrig_one_two_indicator (i j : Fin 2) (K t : ℕ) :
    (B.gradientTrig 1 2).approxEval (indicatorModes i K) (indicatorModes j t) =
      if i = 0 then (8 * B.scale)⁻¹ * ∑ k ∈ range (L + 1),
        -B.swirlShiftMoment (fun m ↦ (quotWeight K m : ℝ)) k * modeHit j 0 (2 * k + 1) t
      else 0 := by
  rw [approxEval_gradientTrig_one_two]
  simp only [swirlDivSinPart_mulModes_indicatorModes]
  split_ifs with hi
  · subst hi
    simp only [gradientQuotPart_indicatorModes]
    rw [sepSum_indicator_eq _ B.swirl (fun m ↦ (quotWeight K m : ℝ))
      (fun l k ↦ swirlShiftCoeff l k), ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [swirlShiftMoment]
    ring
  · obtain rfl := i_eq_one hi
    simp [gradientQuotPart_indicatorModes_one]

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
