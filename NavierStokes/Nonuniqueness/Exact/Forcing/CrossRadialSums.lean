/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialField

/-!
# The derivatives of the radial function of a cross pair up to the order `64`

## Motivation

The remainder of the radial rule for the cross matrix `X` of the pairings of `Q ψ̄_a` with the
odd inverse fields `Φ_b` (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46,
for `Θ_s^v ≤ 33.6`) needs bounds of the derivatives of orders `64` and `1` of the radial
function `Forcing.crossRadialFun` on `[0, 32]`. Which bound follows from the data of the three
objects: the row budgets of the expansion `Q`, the amplitude of the combination `ψ` of Bessel
fields, and the sum of the absolute numerators of the stored field?

## The idea

A term of the radial function is `r` times a radial factor of `Q ψ`, times the radial factor
of a column of the field, times an angular integral. For a field of scale `22` with data rows
the radial factor of a column has the bounds `N · ballRadialBound M'`, with `N` the sum of the
absolute numerators of the column over `|stageScale| · 2^D`
(`iteratedDerivBoundOn_columnRadialFactor`). Up to the order `64` the Leibniz sums are powers:
`ballRadialBound M' e ≤ 32 W ρ_F^e` with `W = (4M'+10)/2^11` and
`ρ_F = 1/32 + (2M'+129)/22`, and the convolution with the bounds
`32 X (1/32 + ρ)^j` of the other factor is `32 X · 32 W N (1/32 + ρ + ρ_F)^n`. The angular
integral is at most the norm of the angular factor of the term of `Q ψ` times `√2` times the
largest value of the angular part of the column, which is at most `2^10 |stageScale|`. So the
scale cancels, and a term is at most a constant times the weight of the term of `Q ψ`, times
the sum of the absolute numerators of the column over `2^D`, times a power of a rate. The
weights of the terms of one radial mode `m` of `Q` add up to at most the row budget `q_m`
times the amplitude of `ψ`, and the numerators of a component add up to at most `S`. This
gives the bound `C · A · ∑_m q_m (1/32 + ρ₀ + (2m+2) π/64 + ρ_F)^n` for `n ≤ 64`.

## Main results

* `Forcing.abs_columnAngular_le_mul_abs_stageScale` (scope: all `L`, components, columns,
  `θ`): an angular part is at most `2^10` times the scale of the first stage.
* `Forcing.integral_sq_mul_sin_le` (all continuous functions bounded by `s`):
  `∫₀^π g² sin θ ≤ 2 s²`.
* `Forcing.abs_integral_gramAngularTerm_mul_columnAngular_le` (all expansions, families,
  terms, columns): the bound of an angular integral of the radial function.
* `Forcing.fieldRadialRate` (definition), `ballRadialBound_le`,
  `sum_choose_mul_mul_ballRadialBound_le` (all `M`, all orders `n ≤ 64`): the Leibniz sums as
  powers.
* `Forcing.sum_sum_sum_cross_weight_le` (all nonnegative weights): the triple sum over the
  terms and the columns from the sums over the terms of one radial mode and over the columns.
* `Forcing.crossTermConstant`, `crossRadialConstant` (definitions),
  `Forcing.abs_iteratedDeriv_crossRadialFun_le` (all expansions with row budgets `qw`, all
  finite families of Bessel modes with rates at most `ρ₀`, all stored odd fields of scale `22`
  with `M'` radial modes, 150 columns, `FieldRows` and sums of absolute numerators at most `S`,
  all `σ`, all orders `n ≤ 64`, all `x ∈ [0, 32]`): the bound of the derivative of order `n`.

## Relations

Uses `iteratedDerivBoundOn_crossRadialFun_Icc` (`Exact/Forcing/CrossRadialBounds.lean`),
`iteratedDerivBoundOn_columnRadialFactor`, `ballRadialBound`
(`Exact/Forcing/CrossRadialField.lean`), `Expansion.gramTermWeight`, `gramTermWeight_nonneg`,
`sum_gramTermWeight_le` (`Exact/Forcing/GramRemainder.lean`),
`Expansion.integral_gramAngularTerm_sq_le` (`Exact/Forcing/GramIntegral.lean`), level 8's
`abs_integral_mul_mul_sin_le`, `angularNormSq`, `gramAmplitude`, `basisRadialRate_nonneg`,
`OddFields.abs_columnAngular_le`, `stageScale_ne_zero` (`Exact/OddFields/StageSound.lean`).
The model of the powers up to the order `64` is level 8's `velRadialBound_le`, and of the sums
`sum_sum_sum_weight_le` and `velCrossBound_le` (`Determinant/VelBallRule.lean`,
`Ball/QGram/GramRemainder.lean`). `Exact/Forcing/CrossRadialConstants.lean` evaluates the sum
over the radial modes for the November data.

## What stays open

Nothing in these statements. The bound is for the orders `n ≤ 64` only: beyond, the products
of the degrees are not bounded by powers of `ρ_F`. The angular integrals are bounded by the
largest value of the angular part of a column, not by its norm in `L²(sin θ dθ)`; for the
column `l` of the radial and of the polar component the norm is smaller by a factor of about
`√(4l + 3)`, which is not used.
-/

@[expose] public noncomputable section

open MeasureTheory Real CAS.Numerics
open PDE.Analysis (IteratedDerivBoundOn)
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball (compensationSlot basisRadialAmplitude
  basisRadialAmplitude_nonneg basisRadialRate basisRadialRate_nonneg angularNormSq
  gramAmplitude abs_integral_mul_mul_sin_le)
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Exact.OddFields
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The angular integrals -/

/-- **An angular part of a column is at most `2^10` times the scale of the first stage**, for
every `L`, every component, every column and every `θ`: the zonal harmonic and the sine are at
most `1` and the scale is `2^-10`; the derivative of the harmonic is at most `2l + 1` and the
scale is `(2l+1)(2l+2) / 2^9`. -/
theorem abs_columnAngular_le_mul_abs_stageScale (L : ℕ) (c : Fin 3) (l : Fin L) (θ : ℝ) :
    |columnAngular L c l θ| ≤ 2 ^ 10 * |stageScale c (l : ℕ)| := by
  have hA := abs_columnAngular_le L c l θ
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases h3 c with rfl | rfl | rfl
  · have h1 : |stageScale 0 (l : ℕ)| = 1 / 2 ^ 10 := by
      change |(1 : ℝ) / 2 ^ 10| = 1 / 2 ^ 10
      exact abs_of_pos (by positivity)
    have hA' : |columnAngular L 0 l θ| ≤ 1 := hA
    rw [h1]
    linarith
  · have h1 : |stageScale 1 (l : ℕ)| =
        (2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) / 2 ^ 9 := by
      change |-((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) / 2 ^ 9| = _
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hA' : |columnAngular L 1 l θ| ≤ 2 * ((l : ℕ) : ℝ) + 1 := hA
    have hl : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h1]
    refine hA'.trans ?_
    have e : (2 : ℝ) ^ 10 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2) / 2 ^ 9) =
        2 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2)) := by ring
    rw [e]
    nlinarith
  · have h1 : |stageScale 2 (l : ℕ)| = 1 / 2 ^ 10 := by
      change |(1 : ℝ) / 2 ^ 10| = 1 / 2 ^ 10
      exact abs_of_pos (by positivity)
    have hA' : |columnAngular L 2 l θ| ≤ 1 := hA
    rw [h1]
    linarith

/-- For a continuous function `g` with `|g| ≤ s`: `∫₀^π g² sin θ dθ ≤ 2 s²`, since
`∫₀^π sin θ dθ = 2`. -/
theorem integral_sq_mul_sin_le {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ}
    (hs : ∀ θ, |g θ| ≤ s) : ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ ≤ 2 * s ^ 2 := by
  have i1 : IntervalIntegrable (fun θ ↦ g θ ^ 2 * sin θ) volume 0 π :=
    ((hg.pow 2).mul continuous_sin).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ s ^ 2 * sin θ) volume 0 π :=
    (continuous_sin.const_mul (s ^ 2)).intervalIntegrable _ _
  have hle : ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ ≤ ∫ θ in (0 : ℝ)..π, s ^ 2 * sin θ := by
    refine intervalIntegral.integral_mono_on pi_pos.le i1 i2 fun θ hθ ↦ ?_
    have hsin := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : g θ ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs θ) 2
    exact mul_le_mul_of_nonneg_right hsq hsin
  have hval : ∫ θ in (0 : ℝ)..π, s ^ 2 * sin θ = 2 * s ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hval] at hle
  exact hle

variable {M L : ℕ} {ι : Type*}

/-- **The bound of an angular integral of the radial function of a cross pair**, for every
expansion, every family of Bessel modes, every term `p = (m, j, a, n)` of row `i` and every
column `l'`: the norm of the angular factor `j` of the mode `a` in `L²(sin θ dθ)` times `√2`
times `2^10 |stageScale i l'|`. By the Cauchy-Schwarz inequality, with the bound of the
angular part of the column. -/
theorem abs_integral_gramAngularTerm_mul_columnAngular_le (Q : Expansion M L)
    (k : ι → ModeKind) (l : ι → ℕ) (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) {L' : ℕ}
    (l' : Fin L') :
    |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular L' i l' θ * sin θ| ≤
      √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) *
        (√2 * (2 ^ 10 * |stageScale i (l' : ℕ)|)) := by
  have h1 := abs_integral_mul_mul_sin_le (Q.continuous_gramAngularTerm k l i p)
    (continuous_columnAngular L' i l')
  have h2 := Real.sqrt_le_sqrt (Q.integral_gramAngularTerm_sq_le k l i p)
  have hs0 : (0 : ℝ) ≤ 2 ^ 10 * |stageScale i (l' : ℕ)| := by positivity
  have h3 : √(∫ θ in (0 : ℝ)..π, columnAngular L' i l' θ ^ 2 * sin θ) ≤
      √2 * (2 ^ 10 * |stageScale i (l' : ℕ)|) := by
    have h := Real.sqrt_le_sqrt (integral_sq_mul_sin_le (continuous_columnAngular L' i l')
      (abs_columnAngular_le_mul_abs_stageScale L' i l'))
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs0] at h
    exact h
  exact h1.trans (mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### The Leibniz sums up to the order `64` -/

/-- The rate of the radial factors of a stored field with `M` radial modes up to the order
`64`: `1/32` for the factor `r` and `(2M + 3 + 2 · 63) / 22` for the largest degree. -/
def fieldRadialRate (M : ℕ) : ℝ := 1 / 32 + ((2 * M + 129 : ℕ) : ℝ) / 22

/-- The rate of the radial factors is not negative. -/
theorem fieldRadialRate_nonneg (M : ℕ) : 0 ≤ fieldRadialRate M := by
  unfold fieldRadialRate
  positivity

/-- **The bounds of `r · ballMode` up to the order `64` are powers**:
`ballRadialBound M n ≤ 32 (4M+10)/2^11 · fieldRadialRate M ^ n` for `n ≤ 64`. Each product of
at most `64` degrees `2M + 3 + 2t` over `22` is at most a power of `(2M + 129) / 22`, and the
binomial sum is the power of the sum of the two rates. -/
theorem ballRadialBound_le (M : ℕ) {n : ℕ} (hn : n ≤ 64) :
    ballRadialBound M n ≤ 32 * ((4 * (M : ℝ) + 10) / 2 ^ 11) * fieldRadialRate M ^ n := by
  have hW : (0 : ℝ) ≤ (4 * (M : ℝ) + 10) / 2 ^ 11 := by positivity
  have hprod : ∀ j ∈ Finset.range (n + 1),
      ∏ t ∈ Finset.range (n - j), ((2 * M + 3 + 2 * t : ℕ) : ℝ) / 22 ≤
        (((2 * M + 129 : ℕ) : ℝ) / 22) ^ (n - j) := by
    intro j _
    calc ∏ t ∈ Finset.range (n - j), ((2 * M + 3 + 2 * t : ℕ) : ℝ) / 22
        ≤ ∏ _t ∈ Finset.range (n - j), ((2 * M + 129 : ℕ) : ℝ) / 22 :=
          Finset.prod_le_prod₀ (fun t _ ↦ by positivity) fun t ht ↦ by
            have h1 := Finset.mem_range.mp ht
            have h' : ((2 * M + 3 + 2 * t : ℕ) : ℝ) ≤ ((2 * M + 129 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 2 * M + 3 + 2 * t ≤ 2 * M + 129)
            exact div_le_div_of_nonneg_right h' (by norm_num)
      _ = (((2 * M + 129 : ℕ) : ℝ) / 22) ^ (n - j) := by
          rw [Finset.prod_const, Finset.card_range]
  unfold ballRadialBound
  calc _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * (1 / 32) ^ j) *
        ((4 * (M : ℝ) + 10) / 2 ^ 11 * (((2 * M + 129 : ℕ) : ℝ) / 22) ^ (n - j)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hprod j hj) hW) (by positivity)
    _ = 32 * ((4 * (M : ℝ) + 10) / 2 ^ 11) * fieldRadialRate M ^ n := by
        rw [fieldRadialRate, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **The Leibniz sum of a term of the radial function up to the order `64`.** For `n ≤ 64`,
nonnegative `X`, `N` and a rate `ρ ≥ 0`, the binomial convolution of the bounds
`32 X (1/32 + ρ)^j` with `N · ballRadialBound M` is at most
`32 X · N · 32 (4M+10)/2^11 · (1/32 + ρ + fieldRadialRate M)^n`. -/
theorem sum_choose_mul_mul_ballRadialBound_le (M : ℕ) {n : ℕ} (hn : n ≤ 64) {X N ρ : ℝ}
    (hX : 0 ≤ X) (hN : 0 ≤ N) (hρ : 0 ≤ ρ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * (1 / 32 + ρ) ^ j) *
        (N * ballRadialBound M (n - j)) ≤
      32 * X * (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11))) *
        (1 / 32 + ρ + fieldRadialRate M) ^ n := by
  calc _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * (1 / 32 + ρ) ^ j) *
        (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11) * fieldRadialRate M ^ (n - j))) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (ballRadialBound_le M ((Nat.sub_le n j).trans hn)) hN)
          (by positivity)
    _ = 32 * X * (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11))) *
        (1 / 32 + ρ + fieldRadialRate M) ^ n := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- The constant of a term of the radial function of a cross pair for a field with `M'`
radial modes: `32 · 32 (4M'+10)/2^11 · √2 · 2^10`. -/
def crossTermConstant (M' : ℕ) : ℝ :=
  32 * (32 * ((4 * (M' : ℝ) + 10) / 2 ^ 11)) * (√2 * 2 ^ 10)

/-- The constant of a term is not negative. -/
theorem crossTermConstant_nonneg (M' : ℕ) : 0 ≤ crossTermConstant M' := by
  unfold crossTermConstant
  positivity

/-- **A term of the bound of the radial function up to the order `64`.** If an angular
integral `I` is at most `r √2 · 2^10 λ` in absolute value, then `|I|` times the Leibniz sum of
`sum_choose_mul_mul_ballRadialBound_le` is at most
`crossTermConstant M · X r · N λ · (1/32 + ρ + fieldRadialRate M)^n`. -/
theorem abs_mul_sum_choose_le (M : ℕ) {n : ℕ} (hn : n ≤ 64) {I r lam X N ρ : ℝ}
    (hI : |I| ≤ r * (√2 * (2 ^ 10 * lam))) (hX : 0 ≤ X) (hN : 0 ≤ N) (hρ : 0 ≤ ρ) :
    |I| * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (32 * X * (1 / 32 + ρ) ^ j) *
        (N * ballRadialBound M (n - j)) ≤
      crossTermConstant M * (X * r * (N * lam) * (1 / 32 + ρ + fieldRadialRate M) ^ n) := by
  have hRF := fieldRadialRate_nonneg M
  have hL := sum_choose_mul_mul_ballRadialBound_le M hn hX hN hρ
  have hd : 0 ≤ 32 * X * (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11))) *
      (1 / 32 + ρ + fieldRadialRate M) ^ n := by positivity
  calc _ ≤ |I| * (32 * X * (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11))) *
        (1 / 32 + ρ + fieldRadialRate M) ^ n) := mul_le_mul_of_nonneg_left hL (abs_nonneg I)
    _ ≤ r * (√2 * (2 ^ 10 * lam)) * (32 * X * (N * (32 * ((4 * (M : ℝ) + 10) / 2 ^ 11))) *
        (1 / 32 + ρ + fieldRadialRate M) ^ n) := mul_le_mul_of_nonneg_right hI hd
    _ = crossTermConstant M * (X * r * (N * lam) * (1 / 32 + ρ + fieldRadialRate M) ^ n) := by
        unfold crossTermConstant
        ring

/-! ### The sums over the terms and the columns -/

/-- The absolute values of numbers over `stageScale c l · 2^D` add up, times the absolute value
of the scale, to the sum of their absolute values over `2^D`. -/
theorem sum_abs_div_stageScale_mul (c : Fin 3) (l D : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    (∑ t, |x t / (stageScale c l * 2 ^ D)|) * |stageScale c l| = (∑ t, |x t|) / 2 ^ D := by
  have hlam : (0 : ℝ) < |stageScale c l| := abs_pos.mpr (stageScale_ne_zero c l)
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have hterm : ∀ t, |x t / (stageScale c l * 2 ^ D)| = |x t| / (|stageScale c l| * 2 ^ D) :=
    fun t ↦ by rw [abs_div, abs_mul, abs_of_pos h2]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.sum_div]
  field_simp

/-- **The triple sum over the terms and the columns.** Let `X i p ≥ 0` be weights of the terms
`p = (m, t)` of the rows `i`, with `∑_t X i (m, t) ≤ qw m · A`, let `Y i l ≥ 0` be weights of
the columns with `∑_l Y i l ≤ Φ`, and let `Z m ≥ 0`. Then
`∑_i ∑_p ∑_l X i p · Y i l · Z p.1 ≤ 3 A Φ ∑_m qw m · Z m`. The sum over `p` and `l` is a
product, and the sum over `p` is taken radial mode by radial mode. -/
theorem sum_sum_sum_cross_weight_le {M : ℕ} {T T' : Type*} [Fintype T] [Fintype T']
    (X : Fin 3 → Fin M × T → ℝ) (Y : Fin 3 → T' → ℝ) (Z : Fin M → ℝ) (qw : Fin M → ℝ)
    {A Φ : ℝ} (hX : ∀ i p, 0 ≤ X i p) (hY : ∀ i l, 0 ≤ Y i l) (hZ : ∀ m, 0 ≤ Z m)
    (hA : ∀ i m, ∑ t, X i (m, t) ≤ qw m * A) (hΦ : ∀ i, ∑ l, Y i l ≤ Φ) :
    ∑ i, ∑ p, ∑ l, X i p * Y i l * Z p.1 ≤ 3 * (A * Φ) * ∑ m, qw m * Z m := by
  have hi : ∀ i : Fin 3, ∑ p, ∑ l, X i p * Y i l * Z p.1 ≤ A * Φ * ∑ m, qw m * Z m := by
    intro i
    have h1 : ∑ p, ∑ l, X i p * Y i l * Z p.1 = (∑ p, X i p * Z p.1) * ∑ l, Y i l := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 : ∑ p, X i p * Z p.1 = ∑ m, Z m * ∑ t, X i (m, t) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have h3 : ∑ p, X i p * Z p.1 ≤ A * ∑ m, qw m * Z m := by
      rw [h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      calc Z m * ∑ t, X i (m, t) ≤ Z m * (qw m * A) :=
            mul_le_mul_of_nonneg_left (hA i m) (hZ m)
        _ = A * (qw m * Z m) := by ring
    have h0 : 0 ≤ ∑ p, X i p * Z p.1 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (hX i p) (hZ p.1)
    have hY0 : 0 ≤ ∑ l, Y i l := Finset.sum_nonneg fun l _ ↦ hY i l
    rw [h1]
    calc (∑ p, X i p * Z p.1) * ∑ l, Y i l ≤ (A * ∑ m, qw m * Z m) * Φ :=
          mul_le_mul h3 (hΦ i) hY0 (h0.trans h3)
      _ = A * Φ * ∑ m, qw m * Z m := by ring
  calc ∑ i, ∑ p, ∑ l, X i p * Y i l * Z p.1 ≤ ∑ _i : Fin 3, A * Φ * ∑ m, qw m * Z m :=
        Finset.sum_le_sum fun i _ ↦ hi i
    _ = 3 * (A * Φ) * ∑ m, qw m * Z m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring

/-! ### The derivatives of the radial function -/

/-- The constant of the derivative bounds of the radial function of a cross pair, for a field
with `M'` radial modes on the grid `2^-D` whose absolute numerators add up to at most `S` in
every component, at the scale `2^-σ`: `2^-σ · crossTermConstant M' · 3 S / 2^D`. -/
def crossRadialConstant (M' D : ℕ) (S : ℝ) (σ : ℕ) : ℝ :=
  1 / 2 ^ σ * (crossTermConstant M' * (3 * (S / 2 ^ D)))

variable [Fintype ι]

/-- **The derivatives of the radial function of a cross pair up to the order `64`.** Let `Q`
be an expansion with row budgets `∑ₙ |q_{smn}| ≤ qw m`, let the Bessel modes of the
combination `ψ` have rates at most `ρ₀ ≥ 0`, and let `B` be a stored odd field of scale `22`
with `M'` radial modes, 150 columns and data rows on the grid `2^-D`, whose absolute
numerators add up to at most `S` in every component. Then for `n ≤ 64` and `x ∈ [0, 32]` the
derivative of order `n` of `crossRadialFun Q k l α w B σ` at `x` is at most
`crossRadialConstant M' D S σ` times the amplitude of `ψ` times
`∑_m qw m (1/32 + ρ₀ + (2m+2) π/64 + fieldRadialRate M')^n`. It is
`iteratedDerivBoundOn_crossRadialFun_Icc` with the bounds of the radial factors of the field,
the bound of the angular integrals, the powers of the Leibniz sums and the sums of the
weights. -/
theorem abs_iteratedDeriv_crossRadialFun_le (Q : Expansion M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) {M' : ℕ} {B : CandidateCoefficients M' 150} {D wd d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D wd d rad sw) (hs : B.scale = 22) (σ : ℕ) {S : ℝ}
    (hS : ∀ c : Fin 3, ∑ l' : Fin 150, ∑ t : Fin (stageCount M' c),
      |(signedSlot wd l' (stageData wd M' rad sw c t) : ℝ)| ≤ S)
    {qw : Fin M → ℝ} (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) {n : ℕ} (hn : n ≤ 64)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 32) :
    |iteratedDeriv n (crossRadialFun Q k l α w B σ) x| ≤
      crossRadialConstant M' D S σ * (gramAmplitude k l α w * ∑ m : Fin M, qw m *
        (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n) := by
  have hRF := fieldRadialRate_nonneg M'
  have hK := crossTermConstant_nonneg M'
  -- one term: an angular integral times a Leibniz sum
  have hterm : ∀ (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (l' : Fin 150),
      |∫ θ in (0 : ℝ)..π, Q.gramAngularTerm k l i p θ * columnAngular 150 i l' θ * sin θ| *
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            (32 * (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
              basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1) *
                (1 / 32 + (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) +
                  (2 * (p.1 : ℝ) + 2) * π / 64)) ^ j) *
              ((∑ t : Fin (stageCount M' i),
                |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ) /
                  (stageScale i l' * 2 ^ D)|) * ballRadialBound M' (n - j)) ≤
        crossTermConstant M' * (Q.gramTermWeight k l α w i p *
          ((∑ t : Fin (stageCount M' i),
            |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D) *
          (1 / 32 + ρ₀ + (2 * (p.1 : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n) := by
    intro i p l'
    have hI := abs_integral_gramAngularTerm_mul_columnAngular_le Q k l i p l'
    have hr0 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l p.2.2.1) (α p.2.2.1)
    have hm0 : (0 : ℝ) ≤ (2 * (p.1 : ℝ) + 2) * π / 64 := by positivity
    have hrate : 0 ≤ basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) +
        (2 * (p.1 : ℝ) + 2) * π / 64 := add_nonneg hr0 hm0
    have hX : 0 ≤ |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (basisRadialAmplitude_nonneg _ _ _ _)
    have hN : 0 ≤ ∑ t : Fin (stageCount M' i),
        |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ) / (stageScale i l' * 2 ^ D)| :=
      Finset.sum_nonneg fun t _ ↦ abs_nonneg _
    have hXr : |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) = Q.gramTermWeight k l α w i p := rfl
    have hNl : (∑ t : Fin (stageCount M' i),
        |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ) / (stageScale i l' * 2 ^ D)|) *
          |stageScale i (l' : ℕ)| =
        (∑ t : Fin (stageCount M' i),
          |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D :=
      sum_abs_div_stageScale_mul i l' D _
    refine (abs_mul_sum_choose_le M' hn hI hX hN hrate).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    rw [hXr, hNl]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (add_nonneg (by norm_num) hrate) hRF) ?_ n)
      (mul_nonneg (Q.gramTermWeight_nonneg k l α w i p)
        (div_nonneg (Finset.sum_nonneg fun t _ ↦ abs_nonneg _) (by positivity)))
    linarith [hρ p.2.2.1]
  -- the sums of the weights
  have hY : ∀ (i : Fin 3) (l' : Fin 150), 0 ≤ (∑ t : Fin (stageCount M' i),
      |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D :=
    fun i l' ↦ div_nonneg (Finset.sum_nonneg fun t _ ↦ abs_nonneg _) (by positivity)
  have hZ : ∀ m : Fin M,
      0 ≤ (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n :=
    fun m ↦ pow_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num) hρ₀)
      (by positivity)) hRF) n
  have hΦ : ∀ i : Fin 3, ∑ l' : Fin 150, (∑ t : Fin (stageCount M' i),
      |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D ≤ S / 2 ^ D := fun i ↦ by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hS i) (by positivity)
  have hfinal : ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin 150,
      Q.gramTermWeight k l α w i p *
        ((∑ t : Fin (stageCount M' i),
          |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D) *
        (1 / 32 + ρ₀ + (2 * (p.1 : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n ≤
      3 * (gramAmplitude k l α w * (S / 2 ^ D)) * ∑ m : Fin M, qw m *
        (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n :=
    sum_sum_sum_cross_weight_le (Q.gramTermWeight k l α w)
      (fun (i : Fin 3) (l' : Fin 150) ↦ (∑ t : Fin (stageCount M' i),
        |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D)
      (fun m : Fin M ↦ (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n)
      qw (Q.gramTermWeight_nonneg k l α w) hY hZ
      (fun i m ↦ Q.sum_gramTermWeight_le k l α w hqw i m) hΦ
  have hpull : ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin 150,
      crossTermConstant M' * (Q.gramTermWeight k l α w i p *
        ((∑ t : Fin (stageCount M' i),
          |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D) *
        (1 / 32 + ρ₀ + (2 * (p.1 : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n) =
      crossTermConstant M' * ∑ i : Fin 3, ∑ p : Fin M × Fin 3 × ι × Fin L, ∑ l' : Fin 150,
        Q.gramTermWeight k l α w i p *
          ((∑ t : Fin (stageCount M' i),
            |(signedSlot wd l' (stageData wd M' rad sw i t) : ℝ)|) / 2 ^ D) *
          (1 / 32 + ρ₀ + (2 * (p.1 : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  -- the bound of `iteratedDerivBoundOn_crossRadialFun_Icc` with the bounds of the field
  have hσ : (0 : ℝ) < 1 / 2 ^ σ := by positivity
  have h := iteratedDerivBoundOn_crossRadialFun_Icc Q k l α w B σ
    (fun i l' ↦ iteratedDerivBoundOn_columnRadialFactor hB hs i l') n x hx
  refine h.trans ?_
  rw [abs_of_pos hσ]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦
    Finset.sum_le_sum fun l' _ ↦ hterm i p l') hσ.le).trans ?_
  refine (le_of_eq (congrArg (fun t : ℝ ↦ 1 / 2 ^ σ * t) hpull)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfinal hK) hσ.le).trans
    (le_of_eq ?_)
  unfold crossRadialConstant
  ring

end NavierStokes.Nonuniqueness.Exact.Forcing
