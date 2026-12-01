/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallEnergy
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRemainder
public import NavierStokes.Nonuniqueness.Ball.QMatrix.Odd

/-!
# Derivative bounds of the ball energy of `q_a - T_a` for the odd fields

The odd analogue of `NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRemainder`. The
radial function `oddTableRadial a = f_qq + 2σ ∑_{i,l} R_{a,i,l} F_{a,i,l} + σ² f_PP` has bounds on
all its derivatives on `[0, 32]` (`iteratedDerivBoundOn_oddTableRadial`): the bounds of the Gram
integrand `f_qq` with the odd amplitude `2000` (`Ball.oddGramAmplitude_le`), the Leibniz convolution
of the bounds of the radial factors `R` (`iteratedDerivBoundOn_oddRadialFactor`) and of the angular
pairings `F` of `Q ψ̄_a` (`Ball.iteratedDerivBoundOn_oddFrameAngularPairing`), and the bound of
`f_PP` (`iteratedDerivBoundOn_oddPPRadial`). Up to the order `64` the bounds of `R` are of
exponential type with the rate `1/32 + 728/22` (`oddInterRadialBound_le`). At the orders `64` and
`1` the derivatives are at most `5 · 10^119` and `3 · 10^13`
(`abs_iteratedDeriv_oddTableRadial_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open MeasureTheory Set Real Finset PDE.Analysis PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.FiniteRank (radialConv_le eigenvectorNormalization_le
  eigenvectorNormalization_sq_le' gramQBudget_nonneg)
open scoped ContDiff

/-! ### Bounds of exponential type up to the order `64` -/

/-- The rate of the odd radial factors up to the order `64`. -/
def oddRadialRate : ℝ := 1 / 32 + 728 / 22

/-- The odd-table radial exponential growth rate is positive, allowing its powers to serve as
derivative majorants. -/
theorem oddRadialRate_pos : 0 < oddRadialRate := by unfold oddRadialRate; norm_num

/-- The bound of `iteratedDerivBoundOn_oddRadialFactor` up to the order `64`. -/
theorem oddInterRadialBound_le {n : ℕ} (hn : n ≤ 64) {N : ℝ} (hN : 0 ≤ N) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        (N * ∏ t ∈ range (n - i), ((602 + 2 * t : ℕ) : ℝ) / 22) ≤
      22 * 32 * N * oddRadialRate ^ n := by
  have hprod : ∀ i ∈ range (n + 1), ∏ t ∈ range (n - i), ((602 + 2 * t : ℕ) : ℝ) / 22 ≤
      (728 / 22) ^ (n - i) := by
    intro i _
    calc ∏ t ∈ range (n - i), ((602 + 2 * t : ℕ) : ℝ) / 22
        ≤ ∏ _t ∈ range (n - i), (728 / 22 : ℝ) :=
          prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
            have h1 := mem_range.mp ht
            have h' : ((602 + 2 * t : ℕ) : ℝ) ≤ 728 := by exact_mod_cast (by omega)
            exact div_le_div_of_nonneg_right h' (by norm_num)
      _ = (728 / 22) ^ (n - i) := by rw [prod_const, card_range]
  calc _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (22 * (32 * (1 / 32) ^ i)) *
        (N * (728 / 22) ^ (n - i)) :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hprod i hi) hN) (by positivity)
    _ = 22 * 32 * N * oddRadialRate ^ n := by
        rw [oddRadialRate, add_pow, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        ring

/-- The bound of `iteratedDerivBoundOn_oddPPRadial` up to the order `64`. -/
theorem prod_oddPPRate_le {n : ℕ} (hn : n ≤ 64) :
    ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 ≤ (1330 / 22) ^ n := by
  calc ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22 ≤ ∏ _t ∈ range n, (1330 / 22 : ℝ) :=
        prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
          have h1 := mem_range.mp ht
          have h' : ((1204 + 2 * t : ℕ) : ℝ) ≤ 1330 := by exact_mod_cast (by omega)
          exact div_le_div_of_nonneg_right h' (by norm_num)
    _ = (1330 / 22) ^ n := by rw [prod_const, card_range]

/-! ### The derivative bounds of the radial function -/

/-- The bounds of the Gram integrand of `Q ψ̄_a` with itself for the odd fields. -/
def oddQQBound (n : ℕ) : ℝ :=
  3 * 32 ^ 2 * (2000 * 2000) * ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
    (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n

/-- The bounds of the pairings of the rows of `Q ψ̄_a` with the angular modes. -/
def oddPairBound (e : ℕ) : ℝ :=
  √2 * 2000 * ∑ m : Fin 300, gramQBudget m * (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ^ e

/-- On `[0,32]`, every compensated odd-field/table-mode angular pairing obeys `oddPairBound`, using
the uniform unit bound for the table mode. -/
theorem iteratedDerivBoundOn_oddQPairing (a : Fin 25) (i : Fin 3) (l : ℕ) :
    IteratedDerivBoundOn (fun r ↦ ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ)
      (Icc 0 32) oddPairBound :=
  iteratedDerivBoundOn_oddFrameAngularPairing a i (continuous_oddThetaMode i l)
    (abs_oddThetaMode_le i l)

/-- The compensated odd-field self-Gram radial integrand obeys `oddQQBound` on `[0,32]`, using the
checked odd amplitude bound 2000 and the compensated-mode rate budgets. -/
theorem iteratedDerivBoundOn_oddQQ (a : Fin 25) :
    IteratedDerivBoundOn (gramRadialFunction publishedCompensation
      (oddCombinationFrame (oddW a) oddRoot) (oddCombinationFrame (oddW a) oddRoot))
      (Icc 0 32) oddQQBound := by
  have h := iteratedDerivBoundOn_gramRadialFunction publishedCompensation
    (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) oddRoot (oddW a)
    (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) oddRoot (oddW a) (ρ := 25 / 4)
    (by norm_num) oddRate_le oddRate_le (qw := fun m ↦ gramQBudget m)
    (fun s m ↦ sum_abs_publishedCompensation_coefficient_le s m)
  refine h.mono fun n ↦ ?_
  have hA := oddGramAmplitude_le a
  unfold oddGramAmplitude at hA
  have hA0 := gramAmplitude_nonneg (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree)
    oddRoot (oddW a)
  have hW : 0 ≤ ∑ m : Fin 300, ∑ m' : Fin 300, gramQBudget m * gramQBudget m' *
      (2 / 32 + 2 * (25 / 4) + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ n :=
    sum_nonneg fun m _ ↦ sum_nonneg fun m' _ ↦ mul_nonneg (mul_nonneg (gramQBudget_nonneg _)
      (gramQBudget_nonneg _)) (pow_nonneg (by positivity) _)
  unfold oddQQBound
  have hAA : gramAmplitude (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree) oddRoot
      (oddW a) * gramAmplitude (fun m ↦ (oddMode m).kind) (fun m ↦ (oddMode m).degree)
        oddRoot (oddW a) ≤ 2000 * 2000 := mul_le_mul hA hA hA0 (by norm_num)
  have := mul_le_mul_of_nonneg_right hAA hW
  nlinarith

/-- The bounds of the derivatives of `∑_{i,l} R_{a,i,l} F_{a,i,l}`. -/
def oddCrossBound (a : Fin 25) (n : ℕ) : ℝ :=
  ∑ i : Fin 3, ∑ l ∈ range 150, ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
    (∑ i' ∈ range (j + 1), (j.choose i' : ℝ) * (22 * (32 * (1 / 32) ^ i')) *
      ((oddInterNorm a i l : ℝ) * ∏ t ∈ range (j - i'), ((602 + 2 * t : ℕ) : ℝ) / 22)) *
    oddPairBound (n - j)

/-- The odd table cross sum obeys the full Leibniz convolution of the smooth radial-factor and
compensated angular-pairing derivative bounds on `[0,32]`. -/
theorem iteratedDerivBoundOn_oddCross (a : Fin 25) :
    IteratedDerivBoundOn (fun r ↦ ∑ i : Fin 3, ∑ l ∈ range 150, oddRadialFactor a i l r *
      ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ) (Icc 0 32)
      (oddCrossBound a) :=
  Ball.IteratedDerivBoundOn.finsetSum (fun i _ ↦ ContDiff.sum fun l _ ↦
    (contDiff_oddRadialFactor a i l).mul (contDiff_oddQPairing a i l)) fun i _ ↦
    Ball.IteratedDerivBoundOn.finsetSum (fun l _ ↦
      (contDiff_oddRadialFactor a i l).mul (contDiff_oddQPairing a i l)) fun l _ ↦
      (iteratedDerivBoundOn_oddRadialFactor a i l).mul (contDiff_oddRadialFactor a i l)
        (contDiff_oddQPairing a i l) (iteratedDerivBoundOn_oddQPairing a i l)

/-- The bounds of the derivatives of the squared stored table field along the radius. -/
def oddPPBound (a : Fin 25) (n : ℕ) : ℝ :=
  968 * (∑ k : Fin 3, (oddAbsSum a k / 2 ^ 37) ^ 2) *
    ∏ t ∈ range n, ((1204 + 2 * t : ℕ) : ℝ) / 22

/-- **The derivative bounds of the radial function of the energy of `q_a - T_a`.** -/
theorem iteratedDerivBoundOn_oddTableRadial (a : Fin 25) :
    IteratedDerivBoundOn (oddTableRadial a) (Icc 0 32) fun n ↦
      oddQQBound n + 2 * eigenvectorNormalization * oddCrossBound a n +
        eigenvectorNormalization ^ 2 * oddPPBound a n := by
  have hqq := contDiff_gramRadialFunction_oddCombination publishedCompensation (oddW a)
    (oddW a) oddRoot
  have hG : ContDiff ℝ ∞ fun r ↦ ∑ i : Fin 3, ∑ l ∈ range 150, oddRadialFactor a i l r *
      ∫ θ in (0 : ℝ)..π, oddQRow a r θ i * oddThetaMode i l θ * sin θ :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦
      (contDiff_oddRadialFactor a i l).mul (contDiff_oddQPairing a i l)
  have h1 := (iteratedDerivBoundOn_oddQQ a).add hqq (contDiff_const.mul hG)
    ((iteratedDerivBoundOn_oddCross a).const_mul (2 * eigenvectorNormalization))
  have h2 := h1.add (hqq.add (contDiff_const.mul hG))
    (contDiff_const.mul (contDiff_oddPPRadial a))
    ((iteratedDerivBoundOn_oddPPRadial a (Icc 0 32)).const_mul (eigenvectorNormalization ^ 2))
  have hσ := eigenvectorNormalization_pos
  refine (h2.congr (funext fun r ↦ ?_)).mono fun n ↦ le_of_eq ?_
  · unfold oddTableRadial
    ring
  · rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * eigenvectorNormalization),
      abs_of_pos (by positivity : (0 : ℝ) < eigenvectorNormalization ^ 2)]
    rfl

/-! ### The bounds at the orders `64` and `1` -/

/-- `∑ₘ qₘ (x_m + 1324887)ᵉ` in natural numbers, `x_m = gramRateNat m`. -/
def oddShiftWeightNat (e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (Nat.pow (Nat.add (gramRateNat m) 1324887) e)) gramQTable 0

/-- The exact shifted natural rate sum at order 64 is bounded by `78*10^111` after removing its
`2^40*40000^64` scaling. -/
theorem oddShiftWeightNat_64_le : oddShiftWeightNat 64 ≤ 78 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
  decide +kernel

/-- The exact shifted natural rate sum at order one is bounded by 521 after removing its
`2^40*40000` scaling. -/
theorem oddShiftWeightNat_one_le : oddShiftWeightNat 1 ≤ 521 * 2 ^ 40 * 40000 := by
  decide +kernel

/-- The sums of the convolved bounds are at most the natural sums `oddShiftWeightNat` over
`2 ^ 40 · 40000 ^ e`. -/
theorem oddShiftWeight_le (e : ℕ) :
    ∑ m : Fin 300, gramQBudget m * (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (oddShiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
  have hpi := Real.pi_lt_d4
  have hterm (m : ℕ) : gramQBudget m *
      (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e ≤
      (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1324887) ^ e / (2 ^ 40 * 40000 ^ e) := by
    have h0 : 0 ≤ oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) := by
      have := oddRadialRate_pos; positivity
    have h1 : oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64) ≤
        ((gramRateNat m : ℝ) + 1324887) / 40000 := by
      have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 2 := by positivity
      have e1 := mul_le_mul_of_nonneg_left hpi.le hm
      simp only [oddRadialRate, gramRateNat, Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
      push_cast
      norm_num at e1 ⊢
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold gramQBudget
    calc (gramQTable.getD m 0 : ℝ) / 2 ^ 40 *
          (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e
        ≤ (gramQTable.getD m 0 : ℝ) / 2 ^ 40 * (((gramRateNat m : ℝ) + 1324887) ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ m ∈ range 300,
        (gramQTable.getD m 0 : ℝ) * ((gramRateNat m : ℝ) + 1324887) ^ e / (2 ^ 40 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ gramQBudget m *
          (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ e) 300]
        exact sum_le_sum fun m _ ↦ hterm m
    _ = (oddShiftWeightNat e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
        unfold oddShiftWeightNat
        simp only [tableSum_eq, gramQTable_length, zero_add, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
        push_cast
        rw [sum_div]

/-- For a stored odd field, the three normalized component absolute coefficient sums total at most
three, since each is at most one. -/
theorem oddAbsSum_sum_le {a : Fin 25} : ∑ k : Fin 3, oddAbsSum a k / 2 ^ 37 ≤ 3 := by
  have h (k : Fin 3) : oddAbsSum a k / 2 ^ 37 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact oddAbsSum_le a.isLt k
  calc ∑ k : Fin 3, oddAbsSum a k / 2 ^ 37 ≤ ∑ _k : Fin 3, (1 : ℝ) := sum_le_sum fun k _ ↦ h k
    _ = 3 := by simp

/-- The squares of the three normalized component absolute coefficient sums also total at most
three, using their nonnegativity and unit bounds. -/
theorem oddAbsSum_sq_sum_le {a : Fin 25} : ∑ k : Fin 3, (oddAbsSum a k / 2 ^ 37) ^ 2 ≤ 3 := by
  have h (k : Fin 3) : (oddAbsSum a k / 2 ^ 37) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ oddAbsSum a k / 2 ^ 37 := div_nonneg (sum_nonneg fun _ _ ↦
      sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have h1 : oddAbsSum a k / 2 ^ 37 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact oddAbsSum_le a.isLt k
    nlinarith
  calc ∑ k : Fin 3, (oddAbsSum a k / 2 ^ 37) ^ 2 ≤ ∑ _k : Fin 3, (1 : ℝ) :=
        sum_le_sum fun k _ ↦ h k
    _ = 3 := by simp

/-- The bound of the cross terms up to the order `64`. -/
theorem oddCrossBound_le (a : Fin 25) {n : ℕ} (hn : n ≤ 64) :
    oddCrossBound a n ≤ 22 * 32 * (√2 * 2000) * 3 *
      ∑ m : Fin 300, gramQBudget m *
        (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n := by
  set W := ∑ m : Fin 300, gramQBudget m *
    (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ n
  have hW : 0 ≤ W := sum_nonneg fun m _ ↦ mul_nonneg (gramQBudget_nonneg _)
    (pow_nonneg (by have := oddRadialRate_pos; positivity) _)
  have hterm (i : Fin 3) (l : ℕ) : ∑ j ∈ range (n + 1), (n.choose j : ℝ) *
      (∑ i' ∈ range (j + 1), (j.choose i' : ℝ) * (22 * (32 * (1 / 32) ^ i')) *
        ((oddInterNorm a i l : ℝ) * ∏ t ∈ range (j - i'), ((602 + 2 * t : ℕ) : ℝ) / 22)) *
      oddPairBound (n - j) ≤ 22 * 32 * (oddInterNorm a i l : ℝ) * (√2 * 2000) * W := by
    have hN : (0 : ℝ) ≤ oddInterNorm a i l := by exact_mod_cast oddInterNorm_nonneg a i l
    exact radialConv_le (by positivity) (fun m : Fin 300 ↦ gramQBudget m)
      (fun m ↦ 25 / 4 + (2 * (m : ℝ) + 2) * π / 64) (fun m ↦ gramQBudget_nonneg _)
      (fun m ↦ by positivity)
      fun j hj ↦ oddInterRadialBound_le (hj.trans hn) hN
  unfold oddCrossBound
  calc _ ≤ ∑ i : Fin 3, ∑ l ∈ range 150, 22 * 32 * (oddInterNorm a i l : ℝ) * (√2 * 2000) * W :=
        sum_le_sum fun i _ ↦ sum_le_sum fun l _ ↦ hterm i l
    _ = 22 * 32 * (√2 * 2000) * W * ∑ i : Fin 3, oddAbsSum a i / 2 ^ 37 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_oddInterNorm, mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ 22 * 32 * (√2 * 2000) * W * 3 :=
        mul_le_mul_of_nonneg_left oddAbsSum_sum_le (by positivity)
    _ = _ := by ring

/-- **The derivative bounds of the radial function at the orders `64` and `1`.** -/
theorem abs_iteratedDeriv_oddTableRadial_le (a : Fin 25) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv 64 (oddTableRadial a) x| ≤ 5 * 10 ^ 119 ∧
      |deriv (oddTableRadial a) x| ≤ 3 * 10 ^ 13 := by
  have hb := iteratedDerivBoundOn_oddTableRadial a
  have hσ := eigenvectorNormalization_pos
  have hσ1 := eigenvectorNormalization_le
  have hσ2 := eigenvectorNormalization_sq_le'
  have hs2 := sqrt_two_le_1415
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hpp (n : ℕ) (hn : n ≤ 64) : oddPPBound a n ≤ 968 * 3 * (1330 / 22) ^ n := by
    unfold oddPPBound
    exact mul_le_mul (mul_le_mul_of_nonneg_left oddAbsSum_sq_sum_le (by norm_num))
      (prod_oddPPRate_le hn) (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hpp0 (n : ℕ) : 0 ≤ oddPPBound a n := by
    unfold oddPPBound
    have : 0 ≤ ∑ k : Fin 3, (oddAbsSum a k / 2 ^ 37) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hcr0 (n : ℕ) : 0 ≤ oddCrossBound a n := by
    unfold oddCrossBound
    refine sum_nonneg fun i _ ↦ sum_nonneg fun l _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (by positivity) (sum_nonneg fun i' _ ↦ mul_nonneg (by positivity)
        (mul_nonneg ?_ (prod_nonneg fun _ _ ↦ by positivity)))) ?_
    · exact_mod_cast oddInterNorm_nonneg a i l
    · unfold oddPairBound
      exact mul_nonneg (by positivity) (sum_nonneg fun m _ ↦ mul_nonneg (gramQBudget_nonneg _)
        (pow_nonneg (by positivity) _))
  refine ⟨(hb 64 x hx).trans ?_, ?_⟩
  · have hqq : oddQQBound 64 ≤ 3 * 32 ^ 2 * (2000 * 2000) * (17 * 10 ^ 108) := by
      unfold oddQQBound
      exact mul_le_mul_of_nonneg_left gramWeight_64_le (by norm_num)
    have hW : ∑ m : Fin 300, gramQBudget m *
        (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 64 ≤ 78 * 10 ^ 111 := by
      refine (oddShiftWeight_le 64).trans ?_
      have h : (oddShiftWeightNat 64 : ℝ) ≤ 78 * 10 ^ 111 * 2 ^ 40 * 40000 ^ 64 := by
        exact_mod_cast oddShiftWeightNat_64_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (oddCrossBound_le a (le_refl 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : oddCrossBound a 64 ≤ 22 * 32 * (1415 / 1000 * 2000) * 3 * (78 * 10 ^ 111) :=
      hcr.trans (by gcongr)
    have hpp64 := hpp 64 le_rfl
    calc oddQQBound 64 + 2 * eigenvectorNormalization * oddCrossBound a 64 +
          eigenvectorNormalization ^ 2 * oddPPBound a 64
        ≤ 3 * 32 ^ 2 * (2000 * 2000) * (17 * 10 ^ 108) +
          2 * (29 / 100) * (22 * 32 * (1415 / 1000 * 2000) * 3 * (78 * 10 ^ 111)) +
          1 / 12 * (968 * 3 * (1330 / 22) ^ 64) := by
          exact add_le_add (add_le_add hqq (mul_le_mul (by linarith) hcr' (hcr0 _) (by norm_num)))
            (mul_le_mul hσ2 hpp64 (hpp0 _) (by norm_num))
      _ ≤ 5 * 10 ^ 119 := by norm_num
  · rw [← iteratedDeriv_one]
    refine (hb 1 x hx).trans ?_
    have hqq : oddQQBound 1 ≤ 3 * 32 ^ 2 * (2000 * 2000) * 2400 := by
      unfold oddQQBound
      exact mul_le_mul_of_nonneg_left gramWeight_one_le (by norm_num)
    have hW : ∑ m : Fin 300, gramQBudget m *
        (oddRadialRate + (25 / 4 + (2 * (m : ℝ) + 2) * π / 64)) ^ 1 ≤ 521 := by
      refine (oddShiftWeight_le 1).trans ?_
      have h : (oddShiftWeightNat 1 : ℝ) ≤ 521 * 2 ^ 40 * 40000 := by
        exact_mod_cast oddShiftWeightNat_one_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcr := (oddCrossBound_le a (by norm_num : 1 ≤ 64)).trans (mul_le_mul_of_nonneg_left hW
      (by positivity))
    have hcr' : oddCrossBound a 1 ≤ 22 * 32 * (1415 / 1000 * 2000) * 3 * 521 :=
      hcr.trans (by gcongr)
    have hpp1 := hpp 1 (by norm_num)
    calc oddQQBound 1 + 2 * eigenvectorNormalization * oddCrossBound a 1 +
          eigenvectorNormalization ^ 2 * oddPPBound a 1
        ≤ 3 * 32 ^ 2 * (2000 * 2000) * 2400 +
          2 * (29 / 100) * (22 * 32 * (1415 / 1000 * 2000) * 3 * 521) +
          1 / 12 * (968 * 3 * (1330 / 22) ^ 1) := by
          exact add_le_add (add_le_add hqq (mul_le_mul (by linarith) hcr' (hcr0 _) (by norm_num)))
            (mul_le_mul hσ2 hpp1 (hpp0 _) (by norm_num))
      _ ≤ 3 * 10 ^ 13 := by norm_num

end NavierStokes.Nonuniqueness.Determinant
