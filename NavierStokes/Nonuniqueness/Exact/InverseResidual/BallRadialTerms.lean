/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialSmooth
public import NavierStokes.Nonuniqueness.Exact.Forcing.SeparatedLeibniz
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRemainder

/-!
# Derivative bounds of the radial function of the pairing of the fields `Q ψ̄_a + P_a`

## Motivation

The radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a` of the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) has a remainder given by bounds of
the derivatives of orders `64` and `1` of the radial function `inverseRadialFun a b` on
`[0, 32]`. Which finite sum bounds them?

## The idea

The radial function is `∑_k ∑_{s, t} R^a_{k s}(r) R^b_{k t}(r) I_{k s t}` over the terms of the
two fields (`inverseRadialFun_eq_sum`). A radial factor of a table coefficient is
`22 c cos β cos 2mβ` with `β = arctan (r / 22)`, a trigonometric sum of degree at most `601` in
`β`, so its derivative of order `e` is at most `22 |c| ∏_{t < e} (601 + 2t) / 22`, which is at
most `22 |c| (727 / 22) ^ e` for `e ≤ 64`. A radial factor of a term of `Q ψ̄_a` is `r` times a
factor with a bound of exponential type, so it has the amplitude `32 |w q| a` and the rate
`1 / 32 + ρ + (2m + 2) π / 64` at every order. Leibniz's rule up to the order `n ≤ 64` then
bounds the derivative of order `n` of the radial function by the sum over the pairs of terms
of `|I_{k s t}|` times the two amplitudes times the `n`-th power of the sum of the two rates.

## Main results

* `FiniteRank.iteratedDerivBoundOn_cos_mul_cos_arctan` (all `m`, all `D ≥ 2m + 1`, all sets):
  the derivatives of `cos β cos 2mβ`, `β = arctan (r / 22)`, are at most
  `∏_{t < n} (D + 2t) / 22`.
* `inverseTermAmp`, `inverseTermRate`, `inverseTermBound` (one example): the amplitude, the rate
  and the bounds at all orders of the radial factor of a term.
* `iteratedDerivBoundOn_inverseRadialTerm` (one example, all terms, all orders, on `[0, 32]`),
  `inverseTermBound_le` (orders `e ≤ 64`): the bounds and their exponential type up to `64`.
* `inverseRadialBound a b n` and `abs_iteratedDeriv_inverseRadialFun_le` (one example, all
  `n ≤ 64`, all points of `[0, 32]`): the finite sum and the bound.
* `abs_integral_ball_inversePairing_sub_le_of_radialBound` (one example, conditional on the
  flags and the table tests of the node family): the Gram entry from the node family with the
  remainder constant of the rule for `inverseRadialBound a b 1` and `inverseRadialBound a b 64`.

## Relations

`Forcing.abs_iteratedDeriv_sum_sum_sum_mul_mul_le`, `Forcing.prod_arctanRate_le_pow`
(`Forcing/SeparatedLeibniz.lean`); `Expansion.iteratedDerivBoundOn_gramRadialTerm`
(`Forcing/GramRemainder.lean`); level 8's `iteratedDerivBoundOn_trigTerms_arctan`,
`cosOneTerms`, `cosTerms` (`Profile/FiniteRank/IntermediateBallDerivs.lean`), whose
`iteratedDerivBoundOn_interRadialFactor` is the bound of the sum over `m` of the factors of its
own table, times `r`; `inverseRadialFun_eq_sum`, `contDiff_inverseRadialTerm`,
`abs_integral_ball_inversePairing_sub_le_of_deriv_bounds` (`BallRadialSmooth.lean`). Level 8's
`prod_ppRate_le` is linked to `Forcing.prod_arctanRate_le_pow` by an `example` at the end.

## What stays open

The value of the finite sum. `inverseRadialBound a b n` is a sum over the pairs of terms; it
splits into the pairs of two table coefficients, the pairs of a table coefficient and a term of
`Q ψ̄`, and the pairs of two terms of `Q ψ̄`. With `|I| ≤ ‖A_s‖ ‖A_t‖` (Cauchy and Schwarz,
`abs_integral_mul_mul_sin_le`), the norms `√2` of the modes of the table and the norms of the
modes of the ball, the three parts are at most

`968 (1454 / 22) ^ n ∑_k S^a_k S^b_k`,
`704 √2 (S^a A_b + S^b A_a) ∑_m q_m (727 / 22 + 1 / 32 + 25 / 4 + (2m + 2) π / 64) ^ n`,
`3 · 32² A_a A_b ∑_{m, m'} q_m q_m' (2 / 32 + 25 / 2 + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ n`,

with the sums `S^c_k = ∑_{m, l} |c_{k m l}|` of the coefficients of the stored table
(`S^c = ∑_k S^c_k`), the amplitudes `A_c ≤ 4500` (`evenPsi_gramAmplitude_le`) and the row
budgets `q_m` of the November `Q` (`gramBudgets_compensation`, which has the third sum:
`2400` for `n = 1`, `4.5 · 10^109` for `n = 64`). None of the three inequalities is written.
The first two need a kernel check of the sums `S^c_k` of the stored table and a kernel
evaluation of the single sum over `m` (the twin of level 8's `shiftWeightNat`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real CAS.Numerics
open PDE.Analysis (IteratedDerivBoundOn iteratedDerivBoundOn_pow TrigTerm trigTermsEval
  trigTermsMul trigTermsNorm trigTermsDegree trigTermsEval_trigTermsMul
  trigTermsNorm_trigTermsMul)
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (compensationSlot evenMode evenRoot basisRadialAmplitude
  basisRadialRate)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- The terms of `cos β cos (2mβ)`: the product of the term `cos β` and the term
`cos (2mβ)`. -/
def cosModeTerms (m : ℕ) : List TrigTerm :=
  trigTermsMul cosOneTerms (cosTerms 1 (fun _ ↦ 1) fun _ ↦ 2 * m)

/-- The terms of `cos β cos (2mβ)` evaluate to this product. -/
theorem trigTermsEval_cosModeTerms (m : ℕ) (β : ℝ) :
    trigTermsEval (cosModeTerms m) β = cos β * cos (2 * m * β) := by
  rw [cosModeTerms, trigTermsEval_trigTermsMul, trigTermsEval_cosOneTerms,
    trigTermsEval_cosTerms, Finset.sum_range_one]
  simp only [Rat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- The coefficients of the terms of `cos β cos (2mβ)` have the sum of absolute values `1`. -/
theorem trigTermsNorm_cosModeTerms (m : ℕ) : trigTermsNorm (cosModeTerms m) = 1 := by
  rw [cosModeTerms, trigTermsNorm_trigTermsMul, trigTermsNorm_cosOneTerms, one_mul,
    trigTermsNorm_cosTerms, Finset.sum_range_one, abs_one]

/-- The terms of `cos β cos (2mβ)` have frequencies at most `2m + 1`. -/
theorem trigTermsDegree_cosModeTerms_le (m : ℕ) :
    trigTermsDegree (cosModeTerms m) ≤ 2 * m + 1 :=
  (trigTermsDegree_trigTermsMul_le _ _).trans (by
    rw [trigTermsDegree_cosOneTerms]
    have h := trigTermsDegree_cosTerms_le (n := 1) (fun _ ↦ (1 : ℚ)) (f := fun _ ↦ 2 * m)
      (D := 2 * m) fun _ _ ↦ le_rfl
    omega)

/-- **The derivatives of `cos β cos (2mβ)` in the radius**, `β = arctan (r / 22)`: for every
`D ≥ 2m + 1` the derivative of order `n` is at most `∏_{t < n} (D + 2t) / 22` in absolute
value, on every set. Level 8's `iteratedDerivBoundOn_interRadialFactor` is the bound of `22 r`
times the sum over `m ≤ 300` of these functions with the coefficients of its table. -/
theorem iteratedDerivBoundOn_cos_mul_cos_arctan {m D : ℕ} (hm : 2 * m + 1 ≤ D) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ cos (arctan (r / 22)) * cos (2 * m * arctan (r / 22))) s
      fun n ↦ ∏ t ∈ Finset.range n, ((D + 2 * t : ℕ) : ℝ) / 22 := by
  have hg := iteratedDerivBoundOn_trigTerms_arctan (cosModeTerms m)
    ((trigTermsDegree_cosModeTerms_le m).trans hm) s
  rw [trigTermsNorm_cosModeTerms] at hg
  refine (hg.congr (funext fun r ↦ trigTermsEval_cosModeTerms m _)).mono fun n ↦ le_of_eq ?_
  simp only [Rat.cast_one, one_mul]

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (iteratedDerivBoundOn_cos_mul_cos_arctan)

/-- **The amplitude of the derivative bounds of the radial factor of a term**: `22 |c_{k m l}|`
for a table coefficient, and `32 |w| |q| a` for a term of `Q ψ̄_a`, with the weight `w` of the
ball mode in the eigenfunction, the coefficient `q` of the entry of `Q` and the amplitude `a`
of the radial factor of the mode. -/
def inverseTermAmp (a : Fin 18) (k : Fin 3) (s : InverseTerm) : ℝ :=
  Sum.elim
    (fun ml : Fin (300 + 1) × Fin 150 ↦
      22 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2|)
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      32 * (|evenCoeff p.2.2.1 a| *
        |compensation.coefficient (compensationSlot k p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (evenMode p.2.2.1).kind (evenMode p.2.2.1).degree
          (evenRoot p.2.2.1) p.2.1)) s

/-- **The rate of the derivative bounds of the radial factor of a term** up to the order `64`:
`727 / 22` for a table coefficient, and `1 / 32 + ρ + (2m + 2) π / 64` for a term of `Q ψ̄_a`
with the rate `ρ` of its ball mode and the radial mode `m` of `Q`. -/
def inverseTermRate (s : InverseTerm) : ℝ :=
  Sum.elim (fun _ : Fin (300 + 1) × Fin 150 ↦ (727 / 22 : ℝ))
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      1 / 32 + (basisRadialRate 32 (evenMode p.2.2.1).degree (evenRoot p.2.2.1) +
        (2 * (p.1 : ℝ) + 2) * π / 64)) s

/-- **The bounds at all orders of the radial factor of a term**:
`22 |c_{k m l}| ∏_{t < n} (601 + 2t) / 22` for a table coefficient, and the amplitude times the
`n`-th power of the rate for a term of `Q ψ̄_a`. -/
def inverseTermBound (a : Fin 18) (k : Fin 3) (s : InverseTerm) (n : ℕ) : ℝ :=
  Sum.elim
    (fun ml : Fin (300 + 1) × Fin 150 ↦
      22 * |tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2| *
        ∏ t ∈ Finset.range n, ((601 + 2 * t : ℕ) : ℝ) / 22)
    (fun p : Fin 300 × Fin 3 × Fin 1257 × Fin 150 ↦
      inverseTermAmp a k (Sum.inr p) * inverseTermRate (Sum.inr p) ^ n) s

/-- **The derivatives of the radial factor of a term on `[0, 32]`** are bounded by
`inverseTermBound`, at all orders. -/
theorem iteratedDerivBoundOn_inverseRadialTerm (a : Fin 18) (k : Fin 3) (s : InverseTerm) :
    IteratedDerivBoundOn (inverseRadialTerm a k s) (Icc 0 32) (inverseTermBound a k s) := by
  rcases s with ml | p
  · have h := (iteratedDerivBoundOn_cos_mul_cos_arctan (m := (ml.1 : ℕ)) (D := 601)
      (by have := ml.1.isLt; omega) (Icc (0 : ℝ) 32)).const_mul
      (22 * tableCoeffs inverseTableLayout inverseTableRow a k ml.1 ml.2)
    refine (h.congr (funext fun r ↦ ?_)).mono fun n ↦ le_of_eq ?_
    · simp only [inverseRadialTerm, Sum.elim_inl]
      ring
    · simp only [inverseTermBound, Sum.elim_inl]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
  · have h32 : (0 : ℝ) < 32 := by norm_num
    have hid : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 1 := by fun_prop
    have hpow := iteratedDerivBoundOn_pow h32 (s := Icc 0 32)
      (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 1
    have hG := compensation.iteratedDerivBoundOn_gramRadialTerm
      (fun m : Fin 1257 ↦ (evenMode m).kind) (fun m ↦ (evenMode m).degree) evenRoot
      (fun m ↦ evenCoeff m a) k p
    have h := hpow.mul_pow hid (compensation.contDiff_gramRadialTerm _ _ _ _ k p) hG
    refine (h.congr (funext fun r ↦ ?_)).mono fun n ↦ le_of_eq ?_
    · simp only [inverseRadialTerm, Sum.elim_inr]
      ring
    · simp only [inverseTermBound, inverseTermAmp, inverseTermRate, Sum.elim_inr]
      ring

/-- **Up to the order `64` the bounds of the radial factor of a term are of exponential
type**, with the amplitude `inverseTermAmp` and the rate `inverseTermRate`. -/
theorem inverseTermBound_le (a : Fin 18) (k : Fin 3) (s : InverseTerm) {e : ℕ} (he : e ≤ 64) :
    inverseTermBound a k s e ≤ inverseTermAmp a k s * inverseTermRate s ^ e := by
  rcases s with ml | p
  · have h := prod_arctanRate_le_pow 601 (c := 22) (by norm_num) (n := e) (N := 63)
      (by omega)
    rw [show ((601 + 2 * 63 : ℕ) : ℝ) = 727 by norm_num] at h
    simp only [inverseTermBound, inverseTermAmp, inverseTermRate, Sum.elim_inl]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact le_of_eq rfl

/-- **The finite sum that bounds the derivative of order `n ≤ 64` of the radial function**:
over the three frame components and the pairs of terms of the two fields, the absolute value
of the angular integral of the two terms, times their amplitudes, times the `n`-th power of the
sum of their rates. -/
def inverseRadialBound (a b : Fin 18) (n : ℕ) : ℝ :=
  ∑ k, ∑ s : InverseTerm, ∑ t : InverseTerm,
    |∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ * inverseAngularTerm k t θ * sin θ| *
      (inverseTermAmp a k s * inverseTermAmp b k t *
        (inverseTermRate s + inverseTermRate t) ^ n)

/-- **The derivatives of the radial function of the pairing of two fields `P_c + Q ψ̄_c`.** For
every order `n ≤ 64` and every `x ∈ [0, 32]`, the derivative of order `n` of
`inverseRadialFun a b` at `x` is at most `inverseRadialBound a b n` in absolute value. -/
theorem abs_iteratedDeriv_inverseRadialFun_le (a b : Fin 18) {n : ℕ} (hn : n ≤ 64) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv n (inverseRadialFun a b) x| ≤ inverseRadialBound a b n := by
  unfold inverseRadialBound
  rw [show inverseRadialFun a b = _ from funext (inverseRadialFun_eq_sum a b)]
  exact abs_iteratedDeriv_sum_sum_sum_mul_mul_le
    (u := fun k s ↦ inverseRadialTerm a k s) (v := fun k t ↦ inverseRadialTerm b k t)
    (fun k s t ↦
      ∫ θ in (0 : ℝ)..π, inverseAngularTerm k s θ * inverseAngularTerm k t θ * sin θ)
    (A := fun k s ↦ inverseTermBound a k s) (B := fun k t ↦ inverseTermBound b k t)
    (fun k s ↦ contDiff_inverseRadialTerm a k s) (fun k t ↦ contDiff_inverseRadialTerm b k t)
    (fun k s ↦ iteratedDerivBoundOn_inverseRadialTerm a k s)
    (fun k t ↦ iteratedDerivBoundOn_inverseRadialTerm b k t)
    (c := fun k s ↦ inverseTermAmp a k s) (ρ := fun _ s ↦ inverseTermRate s)
    (d := fun k t ↦ inverseTermAmp b k t) (σ := fun _ t ↦ inverseTermRate t)
    (fun k s e he ↦ inverseTermBound_le a k s (he.trans hn))
    (fun k t e he ↦ inverseTermBound_le b k t (he.trans hn)) hx

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the node family, with the
remainder of the rule from the finite sums (conditional).** Let the flag of the kernel be `1`
and the test of the table sums pass at all `1280` nodes, and let `c` be at least the remainder
constant of the rule for the bounds `inverseRadialBound a b 1` and `inverseRadialBound a b 64`.
Then for `a ≤ b` the integral over the ball of `inversePairing a b` is within
`tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
G_bb + 2π c` of `G_ab = tabGramValue 18 inverseBallOut a b`. No hypothesis on the radial
function is left. -/
theorem abs_integral_ball_inversePairing_sub_le_of_radialBound
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b)
    {c : ℝ}
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * inverseRadialBound a b 1 * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) *
        (inverseRadialBound a b 64 / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * c :=
  abs_integral_ball_inversePairing_sub_le_of_deriv_bounds hflags habs hab
    (fun x hx ↦ abs_iteratedDeriv_inverseRadialFun_le a b le_rfl hx)
    (fun x hx ↦ by
      rw [← iteratedDeriv_one]
      exact abs_iteratedDeriv_inverseRadialFun_le a b (by norm_num) hx) hc

/-- Level 8's `prod_ppRate_le` is the case `D = 1202`, `c = 22`, `N = 63` of
`Forcing.prod_arctanRate_le_pow`. The type is that of level 8's theorem. -/
example : type_of% @NavierStokes.Nonuniqueness.FiniteRank.prod_ppRate_le := by
  intro n hn
  have h := prod_arctanRate_le_pow 1202 (c := 22) (by norm_num) (n := n) (N := 63) (by omega)
  rwa [show ((1202 + 2 * 63 : ℕ) : ℝ) = 1328 by norm_num] at h

end NavierStokes.Nonuniqueness.Exact.November
