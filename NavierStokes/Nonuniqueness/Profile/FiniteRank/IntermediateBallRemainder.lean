/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallEnergy
public import NavierStokes.Nonuniqueness.Ball.QGram.GramRemainder
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Even

/-!
# Derivative bounds of the ball energy of `q_a - P_a`

The radial function `evenTableRadial a = f_qq - 2σ ∑_{i,l} R_{a,i,l} F_{a,i,l} + σ² f_PP` has
bounds on all its derivatives on `[0, 32]` (`iteratedDerivBoundOn_evenTableRadial`): the bounds
of the Gram integrand `f_qq` (`iteratedDerivBoundOn_gramRadialFunction`), the Leibniz convolution
of the bounds of the radial factors `R` (`iteratedDerivBoundOn_interRadialFactor`) and of the
angular pairings `F` of `Q ψ̄_a` (`iteratedDerivBoundOn_evenFrameAngularPairing`), and the bound
of `f_PP` (`iteratedDerivBoundOn_interPPRadial`). Up to the order `64` the bounds of `R` are of
exponential type with the rate `1/32 + 727/22` (`interRadialBound_le`), and the convolution with
the bounds of `F` is the sum `∑ₘ qₘ (1/32 + 727/22 + 25/4 + (2m+2)π/64)ⁿ` of the compensation
budgets (`radialConv_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Real Finset PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open scoped ContDiff

/-! ### Bounds of exponential type up to the order `64` -/

/-- The rate of the radial factors up to the order `64`. -/
def radialRate : ℝ := 1 / 32 + 727 / 22

/-- The common radial derivative growth rate `1/32 + 727/22` is strictly positive. -/
theorem radialRate_pos : 0 < radialRate := by unfold radialRate; norm_num

/-- The bound of `iteratedDerivBoundOn_interRadialFactor` up to the order `64`. -/
theorem interRadialBound_le {n : ℕ} (hn : n ≤ 64) {N : ℝ} (hN : 0 ≤ N) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        (N * ∏ t ∈ range (n - i), ((601 + 2 * t : ℕ) : ℝ) / 22) ≤
      22 * 32 * N * radialRate ^ n := by
  have hprod : ∀ i ∈ range (n + 1), ∏ t ∈ range (n - i), ((601 + 2 * t : ℕ) : ℝ) / 22 ≤
      (727 / 22) ^ (n - i) := by
    intro i _
    calc ∏ t ∈ range (n - i), ((601 + 2 * t : ℕ) : ℝ) / 22
        ≤ ∏ _t ∈ range (n - i), (727 / 22 : ℝ) :=
          prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
            have h1 := mem_range.mp ht
            have h' : ((601 + 2 * t : ℕ) : ℝ) ≤ 727 := by exact_mod_cast (by omega)
            exact div_le_div_of_nonneg_right h' (by norm_num)
      _ = (727 / 22) ^ (n - i) := by rw [prod_const, card_range]
  calc _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        (N * (727 / 22) ^ (n - i)) :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hprod i hi) hN) (by positivity)
    _ = 22 * 32 * N * radialRate ^ n := by
        rw [radialRate, add_pow, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        ring

/-- The Leibniz convolution of a bound of exponential type up to the order `n` with a sum of
exponential type. -/
theorem radialConv_le {n : ℕ} {cR ρR cF : ℝ} (hcF : 0 ≤ cF)
    {M : ℕ} (q ρ : Fin M → ℝ) (hq : ∀ m, 0 ≤ q m) (hρ : ∀ m, 0 ≤ ρ m) {BR : ℕ → ℝ}
    (hR : ∀ j ≤ n, BR j ≤ cR * ρR ^ j) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * BR j * (cF * ∑ m, q m * ρ m ^ (n - j)) ≤
      cR * cF * ∑ m, q m * (ρR + ρ m) ^ n := by
  have hF : ∀ e, 0 ≤ cF * ∑ m, q m * ρ m ^ e := fun e ↦
    mul_nonneg hcF (sum_nonneg fun m _ ↦ mul_nonneg (hq m) (pow_nonneg (hρ m) e))
  calc _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (cR * ρR ^ j) *
        (cF * ∑ m, q m * ρ m ^ (n - j)) :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hR j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (by positivity)) (hF _)
    _ = cR * cF * ∑ m, q m * (ρR + ρ m) ^ n := by
        simp only [add_pow, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ ↦ sum_congr rfl fun j _ ↦ ?_
        ring

/-- The bound of `iteratedDerivBoundOn_interPPRadial` up to the order `64`. -/
theorem prod_ppRate_le {n : ℕ} (hn : n ≤ 64) :
    ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 ≤ (1328 / 22) ^ n := by
  calc ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22 ≤ ∏ _t ∈ range n, (1328 / 22 : ℝ) :=
        prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
          have h1 := mem_range.mp ht
          have h' : ((1202 + 2 * t : ℕ) : ℝ) ≤ 1328 := by exact_mod_cast (by omega)
          exact div_le_div_of_nonneg_right h' (by norm_num)
    _ = (1328 / 22) ^ n := by rw [prod_const, card_range]

/-! ### The derivative bounds of the radial function -/

/-- The bounds of the Gram integrand of `Q ψ̄_a` with itself. -/
def qqBound (n : ℕ) : ℝ :=
  3 * 32 ^ 2 * (20000 * 20000) * ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
    (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n

/-- The bounds of the pairings of the rows of `Q ψ̄_a` with the angular modes. -/
def pairBound (e : ℕ) : ℝ :=
  √2 * 20000 * ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e

/-- Every derivative-order Gram budget is nonnegative. -/
theorem gramQBudget_nonneg (m : ℕ) : 0 ≤ gramQBudget m := by unfold gramQBudget; positivity

/-- The angular pairing of a compensated frame component with an intermediate mode satisfies the
derivative budgets `pairBound` throughout radii `[0, 32]`. -/
theorem iteratedDerivBoundOn_evenQPairing (a : Fin 19) (i : Fin 3) (l : ℕ) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ)
      (Icc 0 32) pairBound :=
  iteratedDerivBoundOn_evenFrameAngularPairing a i (continuous_thetaMode i l) (abs_thetaMode_le i l)

/-- The compensated even field self-pairing radial integrand satisfies all derivative budgets
`qqBound` on `[0, 32]`. -/
theorem iteratedDerivBoundOn_evenQQ (a : Fin 19) :
    IteratedDerivBoundOn (gramRadialFunction publishedCompensation
      (evenCombinationFrame (evenW a) evenRoot) (evenCombinationFrame (evenW a) evenRoot))
      (Icc 0 32) qqBound := by
  have h := iteratedDerivBoundOn_gramRadialFunction publishedCompensation
    (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot (evenW a)
    (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot (evenW a) (ρ := 25 / 4)
    (by norm_num) evenRate_le evenRate_le (qw := fun m ↦ gramQBudget m)
    (fun s m ↦ sum_abs_publishedCompensation_coefficient_le s m)
  refine h.mono fun n ↦ ?_
  have hA := evenGramAmplitude_le a
  unfold evenGramAmplitude at hA
  have hA0 := gramAmplitude_nonneg (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree)
    evenRoot (evenW a)
  have hW : 0 ≤ ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n :=
    sum_nonneg fun m _ ↦ sum_nonneg fun m' _ ↦ mul_nonneg (mul_nonneg (gramQBudget_nonneg _)
      (gramQBudget_nonneg _)) (pow_nonneg (by positivity) _)
  unfold qqBound
  have hAA : gramAmplitude (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot
      (evenW a) * gramAmplitude (fun m ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree)
        evenRoot (evenW a) ≤ 20000 * 20000 := mul_le_mul hA hA hA0 (by norm_num)
  have := mul_le_mul_of_nonneg_right hAA hW
  nlinarith

/-- The bounds of the derivatives of `∑_{i,l} R_{a,i,l} F_{a,i,l}`. -/
def crossBound (a : Fin 19) (n : ℕ) : ℝ :=
  ∑ i : Fin 3, ∑ l ∈ range 150, ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    (∑ i' ∈ range (j + 1), (j.choose i' : ℝ) * (22 * (32 * (1 / 32) ^ i')) *
      ((interNorm a i l : ℝ) * ∏ t ∈ range (j - i'), ((601 + 2 * t : ℕ) : ℝ) / 22)) *
    pairBound (n - j)

/-- The summed intermediate/compensated cross-pairing integrand satisfies the field-specific
derivative budgets `crossBound` on `[0, 32]`. -/
theorem iteratedDerivBoundOn_evenCross (a : Fin 19) :
    IteratedDerivBoundOn (fun r ↦ ∑ i : Fin 3, ∑ l ∈ range 150, interRadialFactor a i l r *
      ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ) (Icc 0 32)
      (crossBound a) :=
  Ball.IteratedDerivBoundOn.finsetSum (fun i _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_interRadialFactor a i l).mul (contDiff_evenQPairing a i l)) fun i _ ↦
    Ball.IteratedDerivBoundOn.finsetSum (fun l _ ↦
      (contDiff_interRadialFactor a i l).mul (contDiff_evenQPairing a i l)) fun l _ ↦
      (iteratedDerivBoundOn_interRadialFactor a i l).mul (contDiff_interRadialFactor a i l)
        (contDiff_evenQPairing a i l) (iteratedDerivBoundOn_evenQPairing a i l)

/-- The bounds of the derivatives of the squared table field along the radius. -/
def ppBound (a : Fin 19) (n : ℕ) : ℝ :=
  968 * (∑ k : Fin 3, ((coeffAbsSum a k : ℝ) / 2 ^ 30) ^ 2) *
    ∏ t ∈ range n, ((1202 + 2 * t : ℕ) : ℝ) / 22

/-- **The derivative bounds of the radial function of the energy of `q_a - P_a`.** -/
theorem iteratedDerivBoundOn_evenTableRadial (a : Fin 19) :
    IteratedDerivBoundOn (evenTableRadial a) (Icc 0 32) fun n ↦
      qqBound n + 2 * eigenvectorNormalization * crossBound a n +
        eigenvectorNormalization ^ 2 * ppBound a n := by
  have hqq := contDiff_gramRadialFunction_evenCombination publishedCompensation (evenW a)
    (evenW a) evenRoot
  have hG : ContDiff ℝ ∞ fun r ↦ ∑ i : Fin 3, ∑ l ∈ range 150, interRadialFactor a i l r *
      ∫ θ in (0 : ℝ)..π, evenQRow a r θ i * thetaMode i l θ * sin θ :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦
      (contDiff_interRadialFactor a i l).mul (contDiff_evenQPairing a i l)
  have h1 := (iteratedDerivBoundOn_evenQQ a).add hqq (contDiff_const.mul hG)
    ((iteratedDerivBoundOn_evenCross a).const_mul (-(2 * eigenvectorNormalization)))
  have h2 := h1.add (hqq.add (contDiff_const.mul hG))
    (contDiff_const.mul (contDiff_interPPRadial a))
    ((iteratedDerivBoundOn_interPPRadial a (Icc 0 32)).const_mul (eigenvectorNormalization ^ 2))
  have hσ := eigenvectorNormalization_pos
  refine (h2.congr (funext fun r ↦ ?_)).mono fun n ↦ le_of_eq ?_
  · unfold evenTableRadial
    ring
  · rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * eigenvectorNormalization),
      abs_of_pos (by positivity : (0 : ℝ) < eigenvectorNormalization ^ 2)]
    rfl

/-! ### The bounds at the orders `64` and `1` -/

/-- `∑ₘ qₘ (x_m + 1323069)ᵉ` in natural numbers, `x_m = gramRateNat m`. -/
def shiftWeightNat (e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (Nat.pow (Nat.add (gramRateNat m) 1323069) e)) gramQTable 0

/-- The order-64 shifted-weight program satisfies the explicit bound used for the radial quadrature
remainder. -/
theorem shiftWeightNat_64_le : shiftWeightNat 64 ≤ 75 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
  decide +kernel

/-- The order-one shifted-weight program is bounded by `521 * 2^40 * 40000`. -/
theorem shiftWeightNat_one_le : shiftWeightNat 1 ≤ 521 * 2 ^ 40 * 40000 := by
  decide +kernel

/-- The sums of the convolved bounds are at most the natural sums `shiftWeightNat` over
`2 ^ 40 · 40000 ^ e`. -/
theorem shiftWeight_le (e : ℕ) :
    ∑ m : Fin 300, gramQBudget m * (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (shiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
  have hpi := Real.pi_lt_d4
  have hterm (m : ℕ) : gramQBudget m * (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1323069) ^ e / (2 ^ 40 * 40000 ^ e) := by
    have h0 : 0 ≤ radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) := by
      have := radialRate_pos; positivity
    have h1 : radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ≤
        ((gramRateNat m : ℝ) + 1323069) / 40000 := by
      have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 2 := by positivity
      have e1 := mul_le_mul_of_nonneg_left hpi.le hm
      simp only [radialRate, gramRateNat, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
      push_cast
      norm_num at e1 ⊢
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold gramQBudget
    calc (gramQTable.getD m 0 : ℝ) / 2 ^ 40 *
          (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e
        ≤ (gramQTable.getD m 0 : ℝ) / 2 ^ 40 * (((gramRateNat m : ℝ) + 1323069) ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ m ∈ range 300,
        (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1323069) ^ e / (2 ^ 40 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ gramQBudget m *
          (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e) 300]
        exact sum_le_sum fun m _ ↦ hterm m
    _ = (shiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
        unfold shiftWeightNat
        simp only [tableSum_eq, gramQTable_length, zero_add, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
        push_cast
        rw [sum_div]

/-- For every intermediate field, the sum of its three component coefficient budgets is at most
`1885895309 / 2^30`. -/
theorem coeffAbsSum_sum_le (a : Fin 19) :
    ∑ k : Fin 3, ((coeffAbsSum a k : ℝ) / 2 ^ 30) ≤ 1885895309 / 2 ^ 30 := by
  have h : ∑ k : Fin 3, coeffAbsSumTable a k ≤ 1885895309 := by
    revert a; decide
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [coeffAbsSum_eq_table]
  exact_mod_cast h

/-- The sum of the three squared intermediate component budgets is bounded by the certified
numerator at scale `2^60`. -/
theorem coeffAbsSum_sq_sum_le (a : Fin 19) :
    ∑ k : Fin 3, ((coeffAbsSum a k : ℝ) / 2 ^ 30) ^ 2 ≤ 1857953673210522985 / 2 ^ 60 := by
  have h : ∑ k : Fin 3, coeffAbsSumTable a k ^ 2 ≤ 1857953673210522985 := by
    revert a; decide
  simp only [div_pow, ← sum_div]
  rw [show ((2 : ℝ) ^ 30) ^ 2 = 2 ^ 60 by norm_num]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [coeffAbsSum_eq_table]
  exact_mod_cast h

/-- The bound of the cross terms up to the order `64`. -/
theorem crossBound_le (a : Fin 19) {n : ℕ} (hn : n ≤ 64) :
    crossBound a n ≤ 22 * 32 * (√2 * 20000) * (1885895309 / 2 ^ 30) *
      ∑ m : Fin 300, gramQBudget m * (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n := by
  set W := ∑ m : Fin 300, gramQBudget m * (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n
  have hW : 0 ≤ W := sum_nonneg fun m _ ↦ mul_nonneg (gramQBudget_nonneg _)
    (pow_nonneg (by have := radialRate_pos; positivity) _)
  have hterm (i : Fin 3) (l : ℕ) : ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
      (∑ i' ∈ range (j + 1), (j.choose i' : ℝ) * (22 * (32 * (1 / 32) ^ i')) *
        ((interNorm a i l : ℝ) * ∏ t ∈ range (j - i'), ((601 + 2 * t : ℕ) : ℝ) / 22)) *
      pairBound (n - j) ≤ 22 * 32 * (interNorm a i l : ℝ) * (√2 * 20000) * W := by
    have hN : (0 : ℝ) ≤ interNorm a i l := by
      have : (0 : ℚ) ≤ interNorm a i l := sum_nonneg fun _ _ ↦ by positivity
      exact_mod_cast this
    exact radialConv_le (by positivity) (fun m : Fin 300 ↦ gramQBudget m)
      (fun m ↦ 25 / 4 + (2 * (m : ℝ) + 2) * π / 64) (fun m ↦ gramQBudget_nonneg _)
      (fun m ↦ by positivity)
      fun j hj ↦ interRadialBound_le (hj.trans hn) hN
  unfold crossBound
  calc _ ≤ ∑ i : Fin 3, ∑ l ∈ range 150, 22 * 32 * (interNorm a i l : ℝ) * (√2 * 20000) * W :=
        sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦ hterm i l
    _ = 22 * 32 * (√2 * 20000) * W * ∑ i : Fin 3, ((coeffAbsSum a i : ℝ) / 2 ^ 30) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hs := sum_interNorm a i
        have hs' : ∑ l ∈ range 150, (interNorm a i l : ℝ) = (coeffAbsSum a i : ℝ) / 2 ^ 30 := by
          have h := congrArg (fun q : ℚ ↦ (q : ℝ)) hs
          push_cast at h
          exact h
        rw [← hs', mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ 22 * 32 * (√2 * 20000) * W * (1885895309 / 2 ^ 30) :=
        mul_le_mul_of_nonneg_left (coeffAbsSum_sum_le a) (by positivity)
    _ = _ := by ring

/-- The common eigenvector normalization is at most `29/100`. -/
theorem eigenvectorNormalization_le : eigenvectorNormalization ≤ 29 / 100 := by
  rw [eigenvectorNormalization]
  cega

/-- The squared eigenvector normalization is at most `1/12`. -/
theorem eigenvectorNormalization_sq_le' : eigenvectorNormalization ^ 2 ≤ 1 / 12 := by
  rw [eigenvectorNormalization_sq]
  cega

/-- **The derivative bounds of the radial function at the orders `64` and `1`.** -/
theorem abs_iteratedDeriv_evenTableRadial_le (a : Fin 19) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv 64 (evenTableRadial a) x| ≤ 23 * 10 ^ 120 ∧
      |deriv (evenTableRadial a) x| ≤ 3 * 10 ^ 15 := by
  have hb := iteratedDerivBoundOn_evenTableRadial a
  have hσ := eigenvectorNormalization_pos
  have hσ1 := eigenvectorNormalization_le
  have hσ2 := eigenvectorNormalization_sq_le'
  have hs2 := sqrt_two_le_1415
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hpp (n : ℕ) (hn : n ≤ 64) : ppBound a n ≤ 968 * (1857953673210522985 / 2 ^ 60) *
      (1328 / 22) ^ n := by
    unfold ppBound
    exact mul_le_mul (mul_le_mul_of_nonneg_left (coeffAbsSum_sq_sum_le a) (by norm_num))
      (prod_ppRate_le hn) (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hpp0 (n : ℕ) : 0 ≤ ppBound a n := by unfold ppBound; positivity
  have hcr0 (n : ℕ) : 0 ≤ crossBound a n := by
    unfold crossBound
    refine sum_nonneg fun i _ ↦ sum_nonneg fun l _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (by positivity) (sum_nonneg fun i' _ ↦ mul_nonneg (by positivity)
        (mul_nonneg ?_ (prod_nonneg fun _ _ ↦ by positivity)))) ?_
    · have : (0 : ℚ) ≤ interNorm a i l := sum_nonneg fun _ _ ↦ by positivity
      exact_mod_cast this
    · unfold pairBound
      exact mul_nonneg (by positivity) (sum_nonneg fun m _ ↦ mul_nonneg (gramQBudget_nonneg _)
        (pow_nonneg (by positivity) _))
  refine ⟨(hb 64 x hx).trans ?_, ?_⟩
  · have hqq : qqBound 64 ≤ 3 * 32 ^ 2 * (20000 * 20000) * (17 * 10 ^ 108) := by
      unfold qqBound
      exact mul_le_mul_of_nonneg_left gramWeight_64_le (by norm_num)
    have hW : ∑ m : Fin 300, gramQBudget m *
        (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 64 ≤ 75 * 10 ^ 111 := by
      refine (shiftWeight_le 64).trans ?_
      have h : (shiftWeightNat 64 : ℝ) ≤ 75 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
        exact_mod_cast shiftWeightNat_64_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (crossBound_le a (le_refl 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : crossBound a 64 ≤ 22 * 32 * (1415 / 1000 * 20000) * (1885895309 / 2 ^ 30) *
        (75 * 10 ^ 111) := hcr.trans (by gcongr)
    have hpp64 := hpp 64 le_rfl
    calc qqBound 64 + 2 * eigenvectorNormalization * crossBound a 64 +
          eigenvectorNormalization ^ 2 * ppBound a 64
        ≤ 3 * 32 ^ 2 * (20000 * 20000) * (17 * 10 ^ 108) +
          2 * (29 / 100) * (22 * 32 * (1415 / 1000 * 20000) * (1885895309 / 2 ^ 30) *
            (75 * 10 ^ 111)) +
          1 / 12 * (968 * (1857953673210522985 / 2 ^ 60) * (1328 / 22) ^ 64) := by
          exact add_le_add (add_le_add hqq (mul_le_mul (by linarith) hcr' (hcr0 _) (by norm_num)))
            (mul_le_mul hσ2 hpp64 (hpp0 _) (by norm_num))
      _ ≤ 23 * 10 ^ 120 := by norm_num
  · rw [← iteratedDeriv_one]
    refine (hb 1 x hx).trans ?_
    have hqq : qqBound 1 ≤ 3 * 32 ^ 2 * (20000 * 20000) * 2400 := by
      unfold qqBound
      exact mul_le_mul_of_nonneg_left gramWeight_one_le (by norm_num)
    have hW : ∑ m : Fin 300, gramQBudget m *
        (radialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 1 ≤ 521 := by
      refine (shiftWeight_le 1).trans ?_
      have h : (shiftWeightNat 1 : ℝ) ≤ 521 * 2 ^ 40 * 40000 := by
        exact_mod_cast shiftWeightNat_one_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (crossBound_le a (by norm_num : 1 ≤ 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : crossBound a 1 ≤ 22 * 32 * (1415 / 1000 * 20000) * (1885895309 / 2 ^ 30) * 521 :=
      hcr.trans (by gcongr)
    have hpp1 := hpp 1 (by norm_num)
    calc qqBound 1 + 2 * eigenvectorNormalization * crossBound a 1 +
          eigenvectorNormalization ^ 2 * ppBound a 1
        ≤ 3 * 32 ^ 2 * (20000 * 20000) * 2400 +
          2 * (29 / 100) * (22 * 32 * (1415 / 1000 * 20000) * (1885895309 / 2 ^ 30) * 521) +
          1 / 12 * (968 * (1857953673210522985 / 2 ^ 60) * (1328 / 22) ^ 1) := by
          exact add_le_add (add_le_add hqq (mul_le_mul (by linarith) hcr' (hcr0 _) (by norm_num)))
            (mul_le_mul hσ2 hpp1 (hpp0 _) (by norm_num))
      _ ≤ 3 * 10 ^ 15 := by norm_num

end NavierStokes.Nonuniqueness.FiniteRank
