/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Analysis.Smooth.Families.FamilyTorusInverse
import NavierStokes.LeiRen.SmallDivisor

/-!
# The torus inverse loses at most four derivatives

## Motivation

How many derivatives of the source does the inverse of a directional derivative on the torus
cost: four, as the paper states, or five, as the default library proves? On the torus `ℝ² / ℤ²`
let `N = v · ∇` be the derivative in one of the two directions `v` of the construction. For a
smooth function `F` of zero mean the equation `N φ = F` has a unique smooth solution
`φ = N⁻¹ F` of zero mean. Lemma 8.6 of the paper states the bound (8.19),
`‖N⁻¹ F‖_{C^m} ≤ C_m ‖F‖_{C^{m+4}}`, for the direction `v_t`. The estimate (8.10) of the paper,
with `p = 1`, has the same count for the direction `v_r`. Lei and Ren use the count four for
`v_t` in their (4.30); their Lemma 2.2 states three for the plain torus inverse (see "What
stays open"). The default library proves the bound with five derivatives in place of four
(`NavierStokes.SmoothFamilyTorusInverse.inverse_finiteJets`: a jet bound of order `n + 5` for the
source gives a jet bound of order `n` for the inverse). That estimate asks for one more
derivative of the source than (8.19). It is correct, and it suffices for the construction, which
needs only a finite loss. This module proves the count of the paper: four derivatives.

The module answers none of the questions of `Questions.NavierStokes`, so its theorems carry no
tag. It uses the small-divisor constant of `NavierStokes.LeiRen.SmallDivisor`, which serves
question `zoom` (Hou's fifth question).

## The idea

The inverse is the Fourier series of the source with the multiplier `1 / (2πi v · k)`. The
small-divisor bound gives `|v · k|⁻¹ ≤ C (1 + |k|)`. Every derivative of the source gains one
power of the frequency in the decay of its Fourier coefficients. Four more derivatives of the
source than the requested output then leave the bound `(1 + |k|)⁻³` for the terms of the
series, and that is summable in two dimensions.

The fifth derivative of the default library comes from the lattice sum: it sums
`(weight k ^ 4)⁻¹` over `k ∈ ℤ²`, with `weight k = 1 + |k₁| + |k₂|`
(`NavierStokes.SmoothFourierData.summable_weight_inv_four`, by comparison with a product of two
sums of `(1 + |n|)⁻²` over `ℤ`). This module proves that the sum of `(weight k ^ 3)⁻¹` converges
as well, by the same comparison with the real exponent `3/2` in place of `2`. That is the
summable bound `(1 + |k|)⁻³` of the paper, with the weight of the default library in place of
`1 + |k|`. The module then reruns the chain of the default library with `3` in place of `4`:
the Fourier coefficients (`coefficient_seminorm_bound_three`, `coefficient_moment_bound_three`),
the jets of a Fourier multiplier (`norm_jet_applyMultiplier_le_three`) and the inverse.

## Main results

* **definition** `NavierStokes.LeiRen.TorusInverse.jetConstant`: `jetConstant n l` is the
  constant of the jet bound of order `n` for a multiplier of growth order `l`. It is
  `NavierStokes.SmoothFamilyTorusInverse.multiplierJetConstant` with the base value
  `3 ^ (l + 3) * ∑' k, (weight k ^ 3)⁻¹` in place of `3 ^ (l + 4) * ∑' k, (weight k ^ 4)⁻¹`.
* **general lemma** `NavierStokes.LeiRen.TorusInverse.summable_weight_rpow_inv_iff`: the sum of
  `(weight k ^ s)⁻¹` over `k ∈ ℤ²` converges exactly for real `s > 2`. It converges for `s = 3`
  (`NavierStokes.LeiRen.TorusInverse.summable_weight_inv_three`) and diverges for `s = 2`
  (`NavierStokes.LeiRen.TorusInverse.not_summable_weight_inv_two`).
* **general lemma** `NavierStokes.LeiRen.TorusInverse.norm_jet_applyMultiplier_le_three`: let
  `‖m k‖ ≤ B * weight k ^ l` for all `k`, let `f` be a smooth periodic source and let its jets
  of order at most `n + l + 3` be bounded by `C` over a parameter set `S`. Then the jet of order
  `n` of `applyMultiplier m f` is at most `jetConstant n l * B * C` over `S`. The default
  library has `n + l + 4`.
* **general lemma** `NavierStokes.LeiRen.TorusInverse.applyMultiplier_finiteJets_three`: the same
  for all jets of order at most `n`, with one constant that depends only on `n`, `l` and the
  parameter space.
* **general lemma** `NavierStokes.LeiRen.TorusInverse.norm_multiplier_le_weight`:
  `‖multiplier d k‖ ≤ ((3/2 + √2) * ‖omega⁻¹‖) * weight k` for both directions `d` and all
  frequencies `k`, with the small-divisor constant of `NavierStokes.LeiRen.SmallDivisor`. The
  default library has the constant `6` in place of `3/2 + √2`.
* **general lemma** `NavierStokes.LeiRen.TorusInverse.inverse_finiteJets_four`: for both directions
  `d`, every finite-dimensional real normed parameter space (the spaces that the default library
  allows) and every `n` there is `K ≥ 0` such that for every smooth periodic source `f`, every
  parameter set `S` and every `C ≥ 0`, a jet bound of order `n + 4` for `f` over `S` with the
  constant `C` gives a jet bound of order `n` for `inverse d f` with the constant `K * C`. This
  is the count of (8.19) for the direction `Direction.temporal` and the count of (8.10) with
  `p = 1` for `Direction.radial`. `K` is existential and is chosen before `f`, `S` and `C`, as
  in the default library. No zero mean is assumed: the multiplier vanishes at the zero
  frequency.
* **general lemma** `NavierStokes.LeiRen.TorusInverse.nonbarPart_finiteJets_three`: the mean-free
  part `nonbarPart f` with a loss of three derivatives; the default library has four.

## Relations

* The two statements of the default library are corollaries. After `inverse_finiteJets_four` an
  `example` proves the statement of `NavierStokes.SmoothFamilyTorusInverse.inverse_finiteJets`,
  with five derivatives, and after `nonbarPart_finiteJets_three` an `example` proves the
  statement of `NavierStokes.SmoothFamilyTorusInverse.nonbarPart_finiteJets`, with four. Each
  example is stated with `type_of%`, so Lean checks that it is the statement of the default
  library. The corollaries have no names: the folder then has no second declaration whose
  statement is that of a declaration of the default library.
* `inverse_finiteJets_four` is `applyMultiplier_finiteJets_three` at the growth order `l = 1`
  with `norm_multiplier_le_weight`, which uses
  `NavierStokes.LeiRen.SmallDivisor.abs_inv_radialSymbol_le_sharp` and
  `NavierStokes.LeiRen.SmallDivisor.abs_inv_timeSymbol_le_sharp`. `nonbarPart_finiteJets_three`
  is the case `l = 0`.
* `summable_weight_rpow_inv_iff` joins `summable_weight_rpow_inv` and
  `not_summable_weight_inv_two`. `summable_weight_inv_three` is the statement of
  `NavierStokes.SmoothFourierData.summable_weight_inv_four` with the exponent `3` in place of
  `4`.
* No module of the libraries imports this one.

## What stays open

* The paper states (8.19) for one function on the torus. A function on the torus is a source
  that does not depend on the parameter. This module keeps the form of the default library, for
  sources with a parameter, and does not restate the bound for one function.
* The estimates of the default library that use the inverse are not rerun with one derivative
  less. For example `NavierStokes.UniformFourierAlias.realInverse_finiteJets` still asks for
  `m + 5` derivatives. The construction is unchanged.
* No statement with three derivatives is proved. Lei and Ren state `‖g‖_{C^s} ≤ C_s ‖f‖_{C^{s+3}}`
  for the plain torus inverse (their Lemma 2.2). That count uses square-summable Fourier
  coefficients. The argument of this file and of the default library bounds every Fourier
  coefficient by derivatives of the source and sums the bounds. With `q` derivatives more than
  the growth order of the multiplier it needs the sum of `(weight k ^ q)⁻¹` to converge. That
  sum diverges for `q = 2` (`not_summable_weight_inv_two`), so this argument does not give
  three derivatives.
* The estimate (8.10) of the paper for the `p`-fold inverse, with `m + p + 3` derivatives, is not
  stated. `applyMultiplier_finiteJets_three` has this count for a multiplier of growth order
  `l = p`, but the file does not identify the `p`-fold inverse with such a multiplier.
* The loss of three derivatives for `nonbarPart` is what the multiplier chain gives. It is not
  optimal: the mean is an average of the source over the torus, so no loss is needed. This file
  does not prove that.

## Implementation notes

The objects are those of the default library: the inverse `inverse d f` and the jet bounds
`JetBound`, which bound the joint Fréchet derivatives in the parameter and the torus variable
over a parameter set `S` and all torus points. `norm_jet_applyMultiplier_le_three` has the
constant `jetConstant n l` in its statement; in the other jet estimates the constant is
existential.

Adapted proofs. The statements of the following lemmas of the default library contain the
exponent `4` or the loss that it gives, so a call does not suffice. This file repeats their
proofs with `3`. The lattice sum follows `SmoothFourierData.summable_weight_inv_four` and its
two private lemmas, with the real exponent `s / 2` in place of `2` for the sums over `ℤ`. The
other proofs are the same up to the exponent:
`SmoothFourierData.coefficient_seminorm_bound` with the private
`weight_pow_mul_le_inv_four`, and, in `NavierStokes.SmoothFamilyTorusInverse`, the private
`coefficient_moment_bound`, `multiplierJetConstant_nonneg`, `norm_jet_applyMultiplier_le` and
`applyMultiplier_finiteJets`, and the public `multiplierJetConstant`, `inverse_finiteJets` and
`nonbarPart_finiteJets`. `norm_multiplier_le_weight` repeats the proof of
`NavierStokes.TorusInverse.norm_multiplier_le` with the small-divisor bounds
`abs_inv_radialSymbol_le_sharp` and `abs_inv_timeSymbol_le_sharp` of
`NavierStokes.LeiRen.SmallDivisor`.

Lemmas called. The statements of the following lemmas of the default library do not contain the
exponent, so a call suffices. In `NavierStokes.Analysis.Smooth.Families.FamilyTorusInverse`:
`slice_torusXJet`, `norm_torusXJet_le`, `swapTorus_smooth`, `norm_jet_swapTorus` (torus
derivatives of a slice and the exchange of the torus coordinates), `multiplied_coeff_rapid` (the
multiplied coefficients decay rapidly), `JetBound.mono_order`, `JetBound.fixedPartial` (jet
bounds of lower order and of a directional derivative), `fderiv_applyMultiplier`,
`applyMultiplier_smooth` (the derivative of `applyMultiplier` and its smoothness),
`norm_jet_add`, `norm_jet_sum` (jets of sums) and `nonbarPart_eq_applyMultiplier` (the mean-free
part as a multiplier). In `NavierStokes.Torus.Inverse`: `pair_nonzero` (a nonzero frequency has
a nonzero coordinate). The proofs of four of them in the default library
(`multiplied_coeff_rapid`, `fderiv_applyMultiplier`, `applyMultiplier_smooth`,
`nonbarPart_eq_applyMultiplier`: smoothness and differentiation term by term) still use the sum
of `(weight k ^ 4)⁻¹`; this does not enter any statement.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Lemma 8.6 with its proof, estimate (8.19);
  estimate (8.10) in the proof of Lemma 8.2; the small-divisor bound (6.7).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part II*,
  arXiv:2611.06869, Lemma 2.2 and estimate (4.30).
-/

noncomputable section

namespace NavierStokes.LeiRen.TorusInverse

open NavierStokes.TorusInverse NavierStokes.SmoothFamilyTorusInverse
open NavierStokes.ParametricTorusInverse (PolynomialGrowth)
open scoped ContDiff

open NavierStokes.SmoothFamilyTorusInverse (slice_torusXJet norm_torusXJet_le swapTorus_smooth
  norm_jet_swapTorus multiplied_coeff_rapid JetBound.mono_order JetBound.fixedPartial
  fderiv_applyMultiplier applyMultiplier_smooth norm_jet_add norm_jet_sum
  nonbarPart_eq_applyMultiplier)

/-! ## The lattice sum -/

/-- For every real `s > 1`, `(1 + |n|) ^ (-s)` is summable over the integers. The default
library has the case `s = 2` (the private `summable_integer_weight_inv_two` of
`NavierStokes.Analysis.Smooth.FourierData`). -/
theorem summable_integer_weight_rpow_inv {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ s)⁻¹) := by
  have hNat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ s)⁻¹) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 s).mpr hs).congr fun n ↦ ?_
    rw [abs_of_nonneg (by positivity), one_div, add_comm]
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, Nat.abs_cast] using hNat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using hNat

/-- For `s ≥ 0`, `(weight k) ^ (-s)` is at most the product of the one-dimensional factors
`(1 + |k₁|) ^ (-s / 2)` and `(1 + |k₂|) ^ (-s / 2)`, because `weight k` is at least `1 + |k₁|`
and at least `1 + |k₂|`. -/
theorem weight_rpow_inv_le_product {s : ℝ} (hs : 0 ≤ s) (k : Frequency) :
    (weight k ^ s)⁻¹ ≤
      ((1 + |(k.1 : ℝ)|) ^ (s / 2))⁻¹ * ((1 + |(k.2 : ℝ)|) ^ (s / 2))⁻¹ := by
  have hfirst : 1 + |(k.1 : ℝ)| ≤ weight k := by
    unfold weight
    linarith [abs_nonneg (k.2 : ℝ)]
  have hsecond : 1 + |(k.2 : ℝ)| ≤ weight k := by
    unfold weight
    linarith [abs_nonneg (k.1 : ℝ)]
  have hw : weight k ^ s = weight k ^ (s / 2) * weight k ^ (s / 2) := by
    rw [← Real.rpow_add (weight_pos k), add_halves]
  have hs2 : 0 ≤ s / 2 := by positivity
  rw [← mul_inv, hw]
  refine inv_anti₀ (by positivity) ?_
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) hfirst hs2)
    (Real.rpow_le_rpow (by positivity) hsecond hs2) (by positivity)
    (Real.rpow_nonneg (weight_pos k).le _)

/-- For every real `s > 2`, `(weight k) ^ (-s)` is summable over the lattice `ℤ²`. -/
theorem summable_weight_rpow_inv {s : ℝ} (hs : 2 < s) :
    Summable (fun k : Frequency ↦ (weight k ^ s)⁻¹) := by
  have h := summable_integer_weight_rpow_inv (s := s / 2) (by linarith)
  have hprod := h.mul_of_nonneg h (fun n ↦ by positivity) (fun n ↦ by positivity)
  exact Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (Real.rpow_nonneg (weight_pos k).le _))
    (weight_rpow_inv_le_product (by linarith)) hprod

/-- **The lattice sum of the paper.** `(weight k ^ 3)⁻¹` is summable over the lattice `ℤ²`. The
default library has the exponent `4` (`SmoothFourierData.summable_weight_inv_four`).

Why it matters: one power less in the lattice sum is one derivative less in the estimate of the
torus inverse.
Proof idea: the case `s = 3` of `summable_weight_rpow_inv`: `(weight k)⁻³` is at most the product
of `(1 + |k₁|)^(-3/2)` and `(1 + |k₂|)^(-3/2)`, and each factor is summable over `ℤ`. -/
theorem summable_weight_inv_three : Summable (fun k : Frequency ↦ (weight k ^ 3)⁻¹) := by
  simpa only [Real.rpow_ofNat] using summable_weight_rpow_inv (s := 3) (by norm_num)

/-- `(weight k ^ 2)⁻¹` is not summable over the lattice `ℤ²`: over the frequencies `(a, b)` with
`0 ≤ b ≤ a` the terms with a fixed `a` add up to at least `1 / (4 (a + 1))`, and the harmonic
series diverges.

Why it matters: the argument of this module needs a convergent lattice sum, so it cannot give
the loss of three derivatives that Lei and Ren state for the plain torus inverse.
Proof idea: restrict the sum to the quadrant of natural numbers, sum over `b` first and compare
with the harmonic series. -/
theorem not_summable_weight_inv_two :
    ¬ Summable (fun k : Frequency ↦ (weight k ^ 2)⁻¹) := by
  intro h
  -- Restrict the sum to the frequencies with natural coordinates.
  have hinj : Function.Injective (fun a : ℕ × ℕ ↦ (((a.1 : ℤ), (a.2 : ℤ)) : Frequency)) := by
    intro a b hab
    simp only [Prod.mk.injEq, Nat.cast_inj] at hab
    exact Prod.ext hab.1 hab.2
  have h1 : Summable (fun a : ℕ × ℕ ↦ ((1 + (a.1 : ℝ) + (a.2 : ℝ)) ^ 2)⁻¹) := by
    have h0 := h.comp_injective hinj
    simpa only [Function.comp_def, weight, Int.cast_natCast, Nat.abs_cast] using h0
  have h2 : Summable (fun a : ℕ ↦ ∑' b : ℕ, ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹) := h1.prod
  -- For a fixed `a` the terms with `b ≤ a` add up to at least `1 / (4 (a + 1))`.
  have h3 : ∀ a : ℕ, (4 * ((a : ℝ) + 1))⁻¹ ≤ ∑' b : ℕ, ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹ := by
    intro a
    have hs : Summable (fun b : ℕ ↦ ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹) := h1.prod_factor a
    have hterm : ∀ b ∈ Finset.range (a + 1),
        (4 * ((a : ℝ) + 1) ^ 2)⁻¹ ≤ ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹ := by
      intro b hb
      have hba : (b : ℝ) ≤ a := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      refine inv_anti₀ (by positivity) ?_
      nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    calc (4 * ((a : ℝ) + 1))⁻¹
        = ∑ b ∈ Finset.range (a + 1), (4 * ((a : ℝ) + 1) ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
      _ ≤ ∑ b ∈ Finset.range (a + 1), ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' b : ℕ, ((1 + (a : ℝ) + (b : ℝ)) ^ 2)⁻¹ :=
          hs.sum_le_tsum _ (fun b _ ↦ by positivity)
  -- So the harmonic series would converge.
  have h4 : Summable (fun a : ℕ ↦ (4 * ((a : ℝ) + 1))⁻¹) :=
    Summable.of_nonneg_of_le (fun a ↦ by positivity) h3 h2
  have h5 : Summable (fun a : ℕ ↦ 1 / |(a : ℝ) + 1| ^ (1 : ℝ)) := by
    refine (h4.mul_left 4).congr fun a ↦ ?_
    rw [abs_of_nonneg (by positivity), Real.rpow_one]
    field_simp
  exact lt_irrefl 1 ((Real.summable_one_div_nat_add_rpow 1 1).mp h5)

/-- The sum of `(weight k) ^ (-s)` over the lattice `ℤ²` converges exactly for real `s > 2`. So
`3` is the least natural exponent with a convergent sum.

Why it matters: it says how far the argument of this module goes. The uniform majorant by the
weight is summable at the exponent three, which gives the estimate with four derivatives, and
fails at the exponent two. This does not show that four derivatives are optimal: Lei and Ren
state three for the plain torus inverse, with square-summable coefficients, and that estimate
is not formalized.
Proof idea: `summable_weight_rpow_inv` for `s > 2`. For `s ≤ 2` the terms are at least those of
the exponent `2`, because `weight k ≥ 1`, and that sum diverges
(`not_summable_weight_inv_two`). -/
theorem summable_weight_rpow_inv_iff {s : ℝ} :
    Summable (fun k : Frequency ↦ (weight k ^ s)⁻¹) ↔ 2 < s := by
  refine ⟨fun h ↦ ?_, summable_weight_rpow_inv⟩
  by_contra hs
  rw [not_lt] at hs
  refine not_summable_weight_inv_two (Summable.of_nonneg_of_le
    (fun k ↦ inv_nonneg.mpr (pow_nonneg (weight_pos k).le _)) (fun k ↦ ?_) h)
  have h1 : 1 ≤ weight k := by
    unfold weight
    linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
  rw [← Real.rpow_two]
  exact inv_anti₀ (Real.rpow_pos_of_pos (weight_pos k) s)
    (Real.rpow_le_rpow_of_exponent_le h1 hs)

/-! ## The multiplier of the inverse -/

/-- The multiplier `1 / (2πi v · k)` of the inverse grows at most linearly in the weight, with
the small-divisor constant `3/2 + √2` of `NavierStokes.LeiRen.SmallDivisor`:
`‖multiplier d k‖ ≤ ((3/2 + √2) * ‖omega⁻¹‖) * weight k` for both directions `d` and all
frequencies `k`. The default library has `6` in place of `3/2 + √2`
(`NavierStokes.TorusInverse.norm_multiplier_le`), and the constant `1 + 2 √2` of Lei and Ren is
larger (`SmallDivisor.sharp_le`).

Why it matters: the multiplier of the inverse has growth order one in the weight, which is the
loss of one derivative that the small divisors cause.
Proof idea: at the zero frequency the multiplier is zero. Otherwise the sharp small-divisor
bound for the direction applies, and `max(1, |k₁|)` and `max(1, |k₂|)` are at most `weight k`. -/
theorem norm_multiplier_le_weight (d : Direction) (k : Frequency) :
    ‖multiplier d k‖ ≤ ((3 / 2 + Real.sqrt 2) * ‖omega⁻¹‖) * weight k := by
  by_cases hk : k = 0
  · subst k
    simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (weight_pos _).le
  · have h1 : max 1 |(k.1 : ℝ)| ≤ weight k := by
      unfold weight
      exact max_le (by linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)])
        (by linarith [abs_nonneg (k.2 : ℝ)])
    have h2 : max 1 |(k.2 : ℝ)| ≤ weight k := by
      unfold weight
      exact max_le (by linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)])
        (by linarith [abs_nonneg (k.1 : ℝ)])
    have h : |1 / symbol d k| ≤ (3 / 2 + Real.sqrt 2) * weight k := by
      cases d
      · exact (SmallDivisor.abs_inv_radialSymbol_le_sharp k.1 k.2 (pair_nonzero hk)).trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      · exact (SmallDivisor.abs_inv_timeSymbol_le_sharp k.1 k.2 (pair_nonzero hk)).trans
          (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc
      ‖multiplier d k‖ = ‖omega⁻¹‖ * |1 / symbol d k| := by
        simp [multiplier, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, one_div, mul_inv_rev, mul_comm]
      _ ≤ ‖omega⁻¹‖ * ((3 / 2 + Real.sqrt 2) * weight k) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring

/-! ## Fourier coefficients with a loss of three derivatives -/

/-- If `weight k ^ (p + q) * a ≤ C`, then `weight k ^ p * a ≤ C * (weight k ^ q)⁻¹`. The default
library has the case `q = 4` (the private `weight_pow_mul_le_inv_four` of
`NavierStokes.Analysis.Smooth.FourierData`). -/
theorem weight_pow_mul_le_inv {k : Frequency} {p : ℕ} (q : ℕ) {a C : ℝ}
    (h : weight k ^ (p + q) * a ≤ C) : weight k ^ p * a ≤ C * (weight k ^ q)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (weight_pos k) q)]
  calc
    weight k ^ p * a * weight k ^ q = weight k ^ (p + q) * a := by rw [pow_add]; ring
    _ ≤ C := h

/-- Let `f` be a smooth unit-periodic function on the plane. Let `C` bound `f` and the pure
derivatives `∂₁ ^ (p + 3) f` and `∂₂ ^ (p + 3) f` on the unit square. Then the seminorm
`∑' k, weight k ^ p * ‖coefficient f k‖` of the Fourier coefficients is at most
`3 ^ (p + 3) * C * ∑' k, (weight k ^ 3)⁻¹`. This is `SmoothFourierData.coefficient_seminorm_bound`
with `3` in place of `4`; the proof is the same. -/
theorem coefficient_seminorm_bound_three {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : SmoothFourierData.UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖SmoothFourierData.xJet (p + 3) f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖SmoothFourierData.xJet (p + 3) (SmoothFourierData.swapFunction f) (x, y)‖ ≤ C) :
    coeffSeminorm p (SmoothFourierData.coefficient f) ≤
      (3 ^ (p + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹ := by
  have h := (SmoothFourierData.rapid_coefficient hf hp p).tsum_le_tsum
    (fun k ↦ weight_pow_mul_le_inv 3
      (SmoothFourierData.coefficient_polynomial_bound hf hp (p + 3) hzero hfirst hsecond k))
    (summable_weight_inv_three.mul_left (3 ^ (p + 3) * C))
  simpa only [coeffSeminorm, tsum_mul_left] using h

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Let `f` be a smooth periodic source whose jets of order at most `l + 3` are bounded by `C`
over the parameter set `S`. Then for every `p ∈ S` the seminorm
`∑' k, weight k ^ l * ‖coefficient f p k‖` is at most `3 ^ (l + 3) * C * ∑' k, (weight k ^ 3)⁻¹`.
This is the private `coefficient_moment_bound` of the default library with `3` in place of `4`;
the proof is the same. -/
theorem coefficient_moment_bound_three {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (l : ℕ) {C : ℝ} (h : JetBound f S (l + 3) C) (p : P) (hps : p ∈ S) :
    coeffSeminorm l (coefficient f p) ≤
      (3 ^ (l + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹ := by
  apply coefficient_seminorm_bound_three (slice_smooth hf p) (hp p) l
  · intro x _ y _
    simpa only [slice, norm_iteratedFDeriv_zero] using h 0 (by omega) p hps (x, y)
  · intro x _ y _
    rw [← slice_torusXJet hf (l + 3) p]
    exact (norm_torusXJet_le hf (l + 3) (p, (x, y))).trans
      (h (l + 3) le_rfl p hps (x, y))
  · intro x _ y _
    change ‖SmoothFourierData.xJet (l + 3) (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) (l + 3) p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) (l + 3) (p, (x, y))).trans
    rw [norm_jet_swapTorus]
    exact h (l + 3) le_rfl p hps (y, x)

/-! ## Jet bounds for a Fourier multiplier -/

section FiniteDimensional

variable [FiniteDimensional ℝ P]

/-- The constants of the jet bounds for `applyMultiplier`, defined by recursion on the jet order
`n`, for a multiplier of growth order `l`: `jetConstant n l` controls the jet of order `n` from
the jets of the source through the order `n + l + 3`; the three extra orders give the
summability over the lattice. The recursion is that of `multiplierJetConstant` of the default
library; the base value has `3` in place of `4`. -/
def jetConstant : ℕ → ℕ → ℝ
  | 0, l => 3 ^ (l + 3) * ∑' k : Frequency, (weight k ^ 3)⁻¹
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        jetConstant n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        jetConstant n (l + 1)

/-- The constants `jetConstant n l` are nonnegative. -/
theorem jetConstant_nonneg (n l : ℕ) : 0 ≤ jetConstant (P := P) n l := by
  induction n generalizing l with
  | zero =>
      unfold jetConstant
      exact mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ inv_nonneg.mpr (pow_nonneg (weight_pos k).le _))
  | succ n ih =>
      rw [jetConstant]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

/-- **The jet of order `n` of a Fourier multiplier of growth order `l` loses `l + 3`
derivatives.** Let `‖m k‖ ≤ B * weight k ^ l` for all frequencies `k`, with `B ≥ 0`. Let `f` be a
smooth periodic source whose jets of order at most `n + l + 3` are bounded by `C ≥ 0` over the
parameter set `S`. Then for every `p ∈ S` and every `Y` the jet of order `n` of
`applyMultiplier m f` at `(p, Y)` has norm at most `jetConstant n l * B * C`. This is the private
`norm_jet_applyMultiplier_le` of the default library, which asks for order `n + l + 4`; the proof
is the same with `3` in place of `4`.

Why it matters: this is the step in which the lattice sum enters, so it carries the gain of one
derivative to every jet order and every growth order of the multiplier.
Proof idea: induction on `n`. The value is at most the sum of the absolute values of the
multiplied Fourier coefficients, which `l + 3` derivatives of the source bound. A derivative of
`applyMultiplier m f` is a sum of the multipliers applied to the parameter derivatives of `f`
and of the multipliers `m` times a frequency component applied to `f`; the second kind has
growth order `l + 1`, and the induction hypothesis applies to both. -/
theorem norm_jet_applyMultiplier_le_three (n l : ℕ) {m : Frequency → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, ‖m k‖ ≤ B * weight k ^ l)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 3) C)
    (p : P) (hps : p ∈ S) (Y : Plane) :
    ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
      jetConstant (P := P) n l * B * C := by
  have hmg : PolynomialGrowth m := ⟨l, B, hB, hm⟩
  induction n generalizing l m B f C with
  | zero =>
      -- Order zero: the value is at most the sum of the norms of the multiplied coefficients,
      -- and `l + 3` derivatives of the source bound that sum.
      rw [norm_iteratedFDeriv_zero]
      have ha := SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p)
      have hb : coeffSeminorm 0 (fun k ↦ m k * coefficient f p k) ≤
          B * coeffSeminorm l (coefficient f p) := by
        have hb' : ∀ k, ‖m k * coefficient f p k‖ ≤
            B * (weight k ^ l * ‖coefficient f p k‖) := by
          intro k
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (by ring)
        have hh := (multiplied_coeff_rapid hmg hf hp p).summable_norm.tsum_le_tsum hb'
          ((ha l).mul_left B)
        simpa only [coeffSeminorm, pow_zero, one_mul, tsum_mul_left] using hh
      calc
        _ ≤ coeffSeminorm 0 (fun k ↦ m k * coefficient f p k) :=
          norm_series_le Y
        _ ≤ B * coeffSeminorm l (coefficient f p) := hb
        _ ≤ B * ((3 ^ (l + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (coefficient_moment_bound_three hf hp l (by simpa only [zero_add] using h) p hps) hB
        _ = _ := by simp only [jetConstant]; ring
  | succ n ih =>
      -- Order `n + 1`: the parameter derivatives of the source keep the growth order `l`.
      let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
      have hG : ∀ i : BasisIndex P, ContDiff ℝ ∞ (G i) :=
        fun i ↦ parameterPartial_smooth hf _
      have hPG : ∀ i : BasisIndex P, Periodic (G i) :=
        fun i ↦ parameterPartial_periodic hp _
      have hGb : ∀ i : BasisIndex P,
          ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
            jetConstant (P := P) n l * B *
              (‖(parameterBasis i, (0 : Plane))‖ * C) := by
        intro i
        apply ih l hB hm (hG i) (hPG i) (mul_nonneg (norm_nonneg _) hC)
        · have hi := JetBound.fixedPartial hf h (parameterBasis i, (0 : Plane))
          convert! hi using 1
          omega
        · exact hmg
      -- A torus derivative multiplies the multiplier by a frequency: growth order `l + 1`.
      have hmxy {q : Frequency → ℂ} (hq : ∀ k, ‖q k‖ ≤ ‖omega‖ * weight k) (k : Frequency) :
          ‖q k * m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) :=
        (norm_mul_le _ _).trans ((mul_le_mul (hq k) (hm k) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (weight_pos k).le)).trans_eq (by ring))
      have hbshift : JetBound f S (n + (l + 1) + 3) C := by grind
      have hx := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (hmxy norm_freqX_le) hf hp hC hbshift
        hmg.mulX
      have hy := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) (hmxy norm_freqY_le) hf hp hC hbshift
        hmg.mulY
      have hLS (i : BasisIndex P) : ContDiff ℝ ∞
          (fun z : Point P ↦ parameterLift i (applyMultiplier m (G i) z)) :=
        (parameterLift i).contDiff.comp (applyMultiplier_smooth hmg (hG i) (hPG i))
      have hLSum := ContDiff.sum (fun i (_ : i ∈ (Finset.univ : Finset (BasisIndex P))) ↦ hLS i)
      have hLX : ContDiff ℝ ∞
          (fun z : Point P ↦ torusLiftX (P := P) (applyMultiplier (derivX m) f z)) :=
        (torusLiftX (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulX hf hp)
      have hLY : ContDiff ℝ ∞
          (fun z : Point P ↦ torusLiftY (P := P) (applyMultiplier (derivY m) f z)) :=
        (torusLiftY (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulY hf hp)
      -- The derivative is the sum of the parameter terms and of the two torus terms.
      have he : fderiv ℝ (applyMultiplier m f) = fun z : Point P ↦
          (∑ i : BasisIndex P, parameterLift i (applyMultiplier m (G i) z)) +
          torusLiftX (P := P) (applyMultiplier (derivX m) f z) +
          torusLiftY (P := P) (applyMultiplier (derivY m) f z) :=
        funext (fderiv_applyMultiplier hmg hf hp)
      rw [← norm_iteratedFDeriv_fderiv, he]
      -- Bound the jet of order `n` of each term by the induction hypothesis and add.
      apply (norm_jet_add (hLSum.add hLX) hLY n (p, Y)).trans
      apply (add_le_add_left (norm_jet_add hLSum hLX n (p, Y)) _).trans
      apply (add_le_add_left (add_le_add_left (norm_jet_sum hLS n (p, Y)) _) _).trans
      calc
        _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (jetConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) +
            ‖torusLiftX (P := P)‖ *
              (jetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) +
            ‖torusLiftY (P := P)‖ *
              (jetConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
          gcongr with i
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg (hG i) (hPG i)).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hGb i)
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg.mulX hf hp).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hx)
          · exact ((ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
              (applyMultiplier_smooth hmg.mulY hf hp).contDiffAt (mod_cast le_top))).trans
              (by gcongr; exact hy)
        _ = _ := by
          have hs : (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (jetConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) =
              (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                jetConstant (P := P) n l * B * C := by
            simp only [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [jetConstant, hs]
          ring

/-- **Jet bounds for a Fourier multiplier with a loss of `l + 3` derivatives.** For all `n` and
`l` there is a constant `K ≥ 0` with the following property. Let `‖m k‖ ≤ B * weight k ^ l` for
all frequencies `k`, with `B ≥ 0`. Let `f` be a smooth periodic source whose jets of order at most
`n + l + 3` are bounded by `C ≥ 0` over the parameter set `S`. Then the jets of order at most `n`
of `applyMultiplier m f` are bounded by `K * B * C` over `S`. The constant depends only on `n`,
`l` and the parameter space. This is the private `applyMultiplier_finiteJets` of the default
library, which asks for order `n + l + 4`; the proof is the same.

Why it matters: the inverse of the directional derivative and the mean-free part are Fourier
multipliers of growth orders one and zero, so both estimates of this module are cases of this
one.
Proof idea: take for `K` the sum of the constants `jetConstant j l` of
`norm_jet_applyMultiplier_le_three` over `j ≤ n`. -/
theorem applyMultiplier_finiteJets_three (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k, ‖m k‖ ≤ B * weight k ^ l) →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 3) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), jetConstant (P := P) j l
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ ↦ jetConstant_nonneg j l)
  refine ⟨K, hK, fun m B hB hm f S C hf hp hC h j hj p hps Y ↦ ?_⟩
  apply (norm_jet_applyMultiplier_le_three j l hB hm hf hp hC
    (JetBound.mono_order h (by omega)) p hps Y).trans
  have hjK : jetConstant (P := P) j l ≤ K :=
    Finset.single_le_sum (fun k _ ↦ jetConstant_nonneg k l)
      (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjK hB) hC

/-! ## The inverse of the directional derivative -/

/-- **The torus inverse loses at most four derivatives: the count of (8.19) of the paper for
`v_t` and of (8.10) with `p = 1` for `v_r`.** For both
directions `d` and every `n` there is a constant `K ≥ 0` with the following property. Let `f` be
a smooth periodic source whose jets of order at most `n + 4` are bounded by `C ≥ 0` over the
parameter set `S`. Then the jets of order at most `n` of `inverse d f` are bounded by `K * C`
over `S`. The constant is chosen before `f`, `S` and `C`, and `f` need not have zero mean. The
default library asks for order `n + 5` (`SmoothFamilyTorusInverse.inverse_finiteJets`). The
statement holds for every finite-dimensional real normed parameter space `P`; the jets are joint
in the parameter and the torus variable. For a source of zero mean `inverse d f` solves the
equation of the directional derivative (`SmoothFamilyTorusInverse.inverse_solves`).

Why it matters: the Lean estimate now has the count of the paper (Lemma 8.6, (8.19)) and of Lei
and Ren (Part II, (4.30)), and the estimate of the default library is a corollary (the `example`
below). The estimates of the default library that use the inverse are not rerun.
Proof idea: the multiplier of the inverse has growth order one in the weight
(`norm_multiplier_le_weight`), so `applyMultiplier_finiteJets_three` applies with `l = 1`. -/
theorem inverse_finiteJets_four (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 4) C → JetBound (inverse d f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_three (P := P) n 1
  exact ⟨K * ((3 / 2 + Real.sqrt 2) * ‖omega⁻¹‖), by positivity, fun f S C hf hp hC h ↦
    hb (multiplier d) ((3 / 2 + Real.sqrt 2) * ‖omega⁻¹‖) (by positivity)
      (fun k ↦ by simpa only [pow_one] using norm_multiplier_le_weight d k)
      f S C hf hp hC (by simpa only [Nat.add_assoc] using h)⟩

/-- The statement of `SmoothFamilyTorusInverse.inverse_finiteJets` of the default library, with
five derivatives, is a corollary of `inverse_finiteJets_four`: a jet bound of order `n + 5` gives
one of order `n + 4`. -/
example (d : Direction) (n : ℕ) :
    type_of% (SmoothFamilyTorusInverse.inverse_finiteJets (P := P) d n) := by
  obtain ⟨K, hK, hb⟩ := inverse_finiteJets_four (P := P) d n
  exact ⟨K, hK, fun f S C hf hp hC h ↦
    hb f S C hf hp hC (JetBound.mono_order h (by omega))⟩

/-! ## The mean-free part -/

/-- **The mean-free part with a loss of three derivatives.** For every `n` there is a constant
`K ≥ 0` with the following property. Let `f` be a smooth periodic source whose jets of order at
most `n + 3` are bounded by `C ≥ 0` over the parameter set `S`. Then the jets of order at most
`n` of `nonbarPart f` are bounded by `K * C` over `S`. The default library asks for order `n + 4`
(`SmoothFamilyTorusInverse.nonbarPart_finiteJets`).

Why it matters: the statement of the default library, with four derivatives, is a corollary
(the `example` below). The loss of three is what the multiplier chain gives and is not optimal:
the mean is an average of the source, so no loss is needed.
Proof idea: the mean-free part is the Fourier multiplier that is zero at the zero frequency and
one elsewhere, of growth order zero, so `applyMultiplier_finiteJets_three` applies with
`l = 0`. -/
theorem nonbarPart_finiteJets_three (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 3) C → JetBound (nonbarPart f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_three (P := P) n 0
  refine ⟨K, hK, fun f S C hf hp hC h ↦ ?_⟩
  rw [nonbarPart_eq_applyMultiplier hf hp]
  have hm : ∀ k, ‖nonzeroMultiplier k‖ ≤ (1 : ℝ) * weight k ^ 0 := by
    intro k
    by_cases hk : k = 0 <;> simp [nonzeroMultiplier, hk]
  simpa only [mul_one, add_zero] using
    hb nonzeroMultiplier 1 zero_le_one hm f S C hf hp hC (by simpa only [add_zero] using h)

/-- The statement of `SmoothFamilyTorusInverse.nonbarPart_finiteJets` of the default library,
with four derivatives, is a corollary of `nonbarPart_finiteJets_three`. -/
example (n : ℕ) :
    type_of% (SmoothFamilyTorusInverse.nonbarPart_finiteJets (P := P) n) := by
  obtain ⟨K, hK, hb⟩ := nonbarPart_finiteJets_three (P := P) n
  exact ⟨K, hK, fun f S C hf hp hC h ↦
    hb f S C hf hp hC (JetBound.mono_order h (by omega))⟩

end FiniteDimensional

end NavierStokes.LeiRen.TorusInverse

end
