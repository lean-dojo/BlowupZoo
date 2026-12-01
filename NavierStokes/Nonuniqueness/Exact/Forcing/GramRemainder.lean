/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramIntegral
public import NavierStokes.Nonuniqueness.Ball.QGram.GramRemainder
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Sector

/-!
# The radial rule for the Gram matrix of the fields `Q ψ`, for any expansion with budgets

## Motivation

An entry `∫_Ω ⟪Q ψ, Q ψ'⟫` of the Gram matrix behind (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43) is `2π ∫₀³² f` for a smooth radial function `f`
(`Forcing/GramIntegral.lean`). A certificate knows the angular pairing at the nodes of a
quadrature rule, each within an error. How far is the weighted sum of these numbers from the
entry, for the `Q` of any expansion?

## The idea

Each term of the separated integrand is a product of two radial factors of ball modes, two
radial functions of `Q` and a constant angular integral. A radial factor of a mode has the
derivative bounds `a ρᵏ` of level 8, and the `m`-th radial function of `Q` has rate at most
`(2m + 2) π / 64`. So Leibniz's rule bounds every derivative of `f` on `[0, 32]` by

`3 · 32² A A' ∑ₘ ∑ₘ' qₘ qₘ' (2 / 32 + R + (2m + 2) π / 64 + (2m' + 2) π / 64)ᵏ`,

where `R` bounds the sum of the rates of two modes, `qₘ` bounds the sums `∑ₙ |q_{smn}|` of the
six entries, and `A`, `A'` are the amplitudes of the two combinations. The rule of level 8 on `P`
panels of `32` nodes has a remainder in the derivatives of order `1` and `64`, so two double sums
over the radial modes give a constant `c` with remainder at most `A A' c`. The double sums are
natural numbers when `qₘ` comes from a table and `π` is replaced by `3927 / 1250`.

This is not the quadrature of the paper, which uses the seven-point rule of Section 7.2. Both
enclose the same integral.

## Main results

* `Expansion.iteratedDerivBoundOn_gramRadialFunction` (scope: all expansions, all pairs of
  finite combinations, all orders): the derivative bounds of the radial integrand.
* `Expansion.integral_ball_gram_combination_mem` (scope: all expansions with radial Dirichlet
  families, all valid Hermite rules, all numbers of panels): the entry from a rule.
* `GramBudgets` (structure; scope: all expansions, all `R`, `P` and budgets): the facts about an
  expansion, for pairs of modes whose rates add up to at most `R` and a rule with `P` panels: the
  row budgets `qₘ`, the two double sums and the constant.
* `GramBudgets.abs_integral_ball_sub_le` (scope: all expansions with budgets, all pairs of
  combinations with rates within `R`): the entry is `2π` times the rule value of node values
  within `e`, up to `2π (∑ h |wᵢ| e + A A' c)`.
* `GramBudgets.abs_integral_ball_sub_pairing_le` (same scope): the same from approximations `X`
  of the angular pairing at the nodes with errors `ε`: value `2π ∑ₚ ∑ᵢ gramRuleWeight · X`, error
  `2π (∑ₚ ∑ᵢ gramRuleWeight · ε + A A' c)`.
* `GramBudgets.abs_integral_ball_sub_weighted_le` (same scope): the same with weights within `δ`
  of the rule weights and `|X| ≤ T`.
* `abs_sector_gram_sub_le` (scope: all expansions with budgets at `R = 25 / 2`, all valid sectors
  of ball modes, all pairs of weight vectors):
  the entry of two combinations of the modes of a sector, with the amplitudes bounded by the
  data of the sector (`gramAmplitude_le_sector`).
* `rateNat`, `tableWeightNat`, `tableBudget`, `tableWeight_le_of_nat`,
  `sum_abs_coefficient_le_tableBudget` (scope: all tables of row budgets, all base rates, all
  orders; the last one: all expansions of size `300 × 150` with `RowsOf`): the double sums and
  the row budgets from natural-number checks.
* `gramBudgets_ofMarch_published` (one example): level 8's numbers are an instance, and three
  `example`s derive level 8's statements.

## Relations

The separated integrand and the bounds of the angular integrals are those of
`Forcing/GramIntegral.lean`. `TrigFamily.iteratedDerivBoundOn_mode_rate`
(`Ball/Pairing/Entry.lean`) gives the rates of the radial functions of `Q`;
`iteratedDerivBoundOn_basisFrameRadial`, `gramAmplitude`, `sum_sum_sum_weight_le`,
`mem_Icc_of_mem_panel`, `radialRule`, `ballQuadratureValue`, `ballQuadratureError`, `tableSum`
and `tableAll` are level 8's. `Sector` and `Sector.Valid` are the ball lane's
(`Ball/Pairing/Sector.lean`), and `RowsOf`, `rowAbsSum` its coefficient rows. Level 8 proves the
same statements for its own coefficient structure and its own two numbers
(`iteratedDerivBoundOn_gramRadialFunction`, `integral_ball_gram_combination_mem`,
`abs_integral_ball_gram_combination_sub_le'`, `gramWeight_le`); the proofs of the first two are
level 8's with the modes of the expansion. The November instance of `GramBudgets` is in
`ExactCert/Forcing/GramBudget.lean`, and level 8's integer node weights are an instance of the
weights in `Forcing/GramNodeWeights.lean`.

## What stays open

The approximations of the angular pairing at the nodes and the amplitudes of the November
combinations are inputs. One rate bound `R` serves all pairs of modes of the two combinations; a
smaller constant for the modes of low rate needs the combinations split by rate, which the
statements allow but do not do.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.5.1, p. 43; Section 7.2,
  p. 66.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset
open PDE.Analysis PDE.Fluid.Stokes.Ball NavierStokes.SpectralProfile
open CAS.Continuum CAS.Continuum.HermiteRule CAS.Numerics
open NavierStokes.Nonuniqueness.Ball (compensationSlot basisFrameRadial BasisParameters
  contDiff_basisFrameRadial basisRadialAmplitude basisRadialAmplitude_nonneg basisRadialRate
  basisRadialRate_nonneg iteratedDerivBoundOn_basisFrameRadial combinationFrame angularNormSq
  gramModeAmplitude gramAmplitude gramAmplitude_nonneg gramAmplitude_le sum_sum_sum_weight_le
  mem_Icc_of_mem_panel radialRule radialRule_valid radialRule_weight_pos
  radialRule_slopeMass_le radialRule_nodalSquareIntegral_le ballQuadratureValue
  ballQuadratureError IteratedDerivBoundOn.finsetSum tableSum tableSum_eq tableAll tableAll_spec
  gramQTable gramQBudget gramRateNat gramWeightNat gramWeight_one_le gramWeight_64_le
  gram_remainder_constant_le sum_abs_publishedCompensation_coefficient_le)
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing (Sector RowsOf rowAbsSum rowAbsSum_eq
  numerator)
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L) {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Derivative bounds -/

omit [Fintype ι] in
/-- The radial factor of the term `p = (m, j, a, n)` has the bounds
`|wₐ qₘₙ| aₐⱼ (ρₐ + (2m + 2) π / 64) ^ k` on `[0, 32]`. -/
theorem iteratedDerivBoundOn_gramRadialTerm (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) :
    IteratedDerivBoundOn (Q.gramRadialTerm k l α w i p) (Icc 0 32) fun e ↦
      |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
        basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * (p.1 : ℝ) + 2) * π / 64) ^ e := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hR := iteratedDerivBoundOn_basisFrameRadial h32 (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1
  have hm := (Q.radial (compensationSlot i p.2.1)).iteratedDerivBoundOn_mode_rate p.1
    (Icc (0 : ℝ) 32)
  have hprod := (hR.mul_pow (contDiff_basisFrameRadial _ _ _ _ _)
    (((Q.radial _).contDiff_mode _).comp (by fun_prop)) hm).const_mul
      (w p.2.2.1 * Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2)
  refine (hprod.congr rfl).mono fun e ↦ le_of_eq ?_
  rw [abs_mul]
  ring

/-- The weight `|wₐ| |qₘₙ| aₐⱼ ‖Sₐⱼ‖` of the term `p = (m, j, a, n)` of row `i`. -/
def gramTermWeight (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) : ℝ :=
  |w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
    basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
      √(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1)

omit [Fintype ι] in
/-- The weights of the terms are nonnegative. -/
theorem gramTermWeight_nonneg (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) (i : Fin 3)
    (p : Fin M × Fin 3 × ι × Fin L) : 0 ≤ Q.gramTermWeight k l α w i p :=
  mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (basisRadialAmplitude_nonneg _ _ _ _)) (Real.sqrt_nonneg _)

/-- The weights of the terms of one radial mode add up to at most `qₘ` times the amplitude of
the combination, for row budgets `∑ₙ |q_{smn}| ≤ qₘ`. -/
theorem sum_gramTermWeight_le (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ) {qw : Fin M → ℝ}
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) (i : Fin 3) (m : Fin M) :
    ∑ t : Fin 3 × ι × Fin L, Q.gramTermWeight k l α w i (m, t) ≤
      qw m * gramAmplitude k l α w := by
  set c : Fin 3 → ι → ℝ := fun j a ↦ |w a| * basisRadialAmplitude (k a) (l a) (α a) j *
    √(angularNormSq (k a) (l a) j) with hc
  have hc0 (j : Fin 3) (a : ι) : 0 ≤ c j a :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (basisRadialAmplitude_nonneg _ _ _ _))
      (Real.sqrt_nonneg _)
  calc ∑ t : Fin 3 × ι × Fin L, Q.gramTermWeight k l α w i (m, t)
      = ∑ j, ∑ a, c j a * ∑ n, |Q.coefficient (compensationSlot i j) m n| := by
        simp only [Fintype.sum_prod_type, gramTermWeight, hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    _ ≤ ∑ j, ∑ a, c j a * qw m :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (hqw _ m) (hc0 j a)
    _ = qw m * gramAmplitude k l α w := by
        simp only [gramAmplitude, gramModeAmplitude, hc, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **Derivative bounds of the Gram integrand.** For two combinations whose modes have rates
`(l + |α|) / 32` that add up to at most `R` in every pair, and row budgets `∑ₙ |q_{smn}| ≤ qₘ` of
the six entries, every derivative of the radial integrand is bounded on `[0, 32]` by
`3 · 32² A A' ∑ₘ ∑ₘ' qₘ qₘ' (2 / 32 + R + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ k`, with the
amplitudes `A`, `A'` of the combinations. The factor `3` counts the rows of `Q`, and `32²` and
`2 / 32` come from `r²`. -/
theorem iteratedDerivBoundOn_gramRadialFunction (k : ι → ModeKind) (l : ι → ℕ) (α w : ι → ℝ)
    (k' : κ → ModeKind) (l' : κ → ℕ) (α' w' : κ → ℝ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    {qw : Fin M → ℝ} (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m) :
    IteratedDerivBoundOn (Q.gramRadialFunction 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w')) (Icc 0 32) fun e ↦
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') *
          ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
            (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e := by
  set σ : Fin M → Fin M → ℝ := fun m m' ↦
    R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 with hσ
  set X := Q.gramTermWeight k l α w with hX
  set X' := Q.gramTermWeight k' l' α' w' with hX'
  set h : Fin 3 → Fin M × Fin 3 × ι × Fin L → Fin M × Fin 3 × κ × Fin L → ℝ → ℝ :=
    fun i p p' r ↦ Q.gramRadialTerm k l α w i p r * Q.gramRadialTerm k' l' α' w' i p' r *
      Q.gramAngularIntegral k l k' l' i p p' with hh
  have hhc (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (p' : Fin M × Fin 3 × κ × Fin L) :
      ContDiff ℝ ∞ (h i p p') :=
    ((Q.contDiff_gramRadialTerm k l α w i p).mul
      (Q.contDiff_gramRadialTerm k' l' α' w' i p')).mul contDiff_const
  have hterm (i : Fin 3) (p : Fin M × Fin 3 × ι × Fin L) (p' : Fin M × Fin 3 × κ × Fin L) :
      IteratedDerivBoundOn (h i p p') (Icc 0 32) fun e ↦ X i p * X' i p' * σ p.1 p'.1 ^ e := by
    have hu := Q.iteratedDerivBoundOn_gramRadialTerm k l α w i p
    have hv := Q.iteratedDerivBoundOn_gramRadialTerm k' l' α' w' i p'
    have huv := (hu.mul_pow (Q.contDiff_gramRadialTerm k l α w i p)
      (Q.contDiff_gramRadialTerm k' l' α' w' i p') hv).const_mul
        (Q.gramAngularIntegral k l k' l' i p p')
    refine (huv.congr (funext fun r ↦ by simp only [hh]; ring)).mono fun e ↦ ?_
    have hI := Q.abs_gramAngularIntegral_le k l k' l' i p p'
    have hr0 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l p.2.2.1) (α p.2.2.1)
    have hr0' := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) (l' p'.2.2.1) (α' p'.2.2.1)
    have hm0 : (0 : ℝ) ≤ (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hm0' : (0 : ℝ) ≤ (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64 := by positivity
    have hrate : basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 +
        (basisRadialRate 32 (l' p'.2.2.1) (α' p'.2.2.1) + (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64) ≤
        σ p.1 p'.1 := by
      simp only [hσ]
      linarith [hR p.2.2.1 p'.2.2.1]
    have hpow := pow_le_pow_left₀ (by positivity) hrate e
    have ha := basisRadialAmplitude_nonneg (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1
    have ha' := basisRadialAmplitude_nonneg (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1
    calc |Q.gramAngularIntegral k l k' l' i p p'| *
          (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
            basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (|w' p'.2.2.1| * |Q.coefficient (compensationSlot i p'.2.1) p'.1 p'.2.2.2| *
            basisRadialAmplitude (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1) *
          (basisRadialRate 32 (l p.2.2.1) (α p.2.2.1) + (2 * ((p.1 : ℕ) : ℝ) + 2) * π / 64 +
            (basisRadialRate 32 (l' p'.2.2.1) (α' p'.2.2.1) +
              (2 * ((p'.1 : ℕ) : ℝ) + 2) * π / 64)) ^ e)
        ≤ (√(angularNormSq (k p.2.2.1) (l p.2.2.1) p.2.1) *
            √(angularNormSq (k' p'.2.2.1) (l' p'.2.2.1) p'.2.1)) *
          (|w p.2.2.1| * |Q.coefficient (compensationSlot i p.2.1) p.1 p.2.2.2| *
            basisRadialAmplitude (k p.2.2.1) (l p.2.2.1) (α p.2.2.1) p.2.1 *
          (|w' p'.2.2.1| * |Q.coefficient (compensationSlot i p'.2.1) p'.1 p'.2.2.2| *
            basisRadialAmplitude (k' p'.2.2.1) (l' p'.2.2.1) (α' p'.2.2.1) p'.2.1) *
          σ p.1 p'.1 ^ e) := by
          refine mul_le_mul hI (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
            (by positivity)
      _ = X i p * X' i p' * σ p.1 p'.1 ^ e := by
          simp only [hX, hX', gramTermWeight]
          ring
  have hsq : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hpow := iteratedDerivBoundOn_pow (by norm_num : (0 : ℝ) < 32) (s := Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 2
  have hfull := IteratedDerivBoundOn.finsetSum (t := Finset.univ)
    (f := fun i r ↦ ∑ p, ∑ p', r ^ 2 * h i p p' r)
    (fun i _ ↦ ContDiff.sum fun p _ ↦ ContDiff.sum fun p' _ ↦ hsq.mul (hhc i p p'))
    fun i _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
      (f := fun p r ↦ ∑ p', r ^ 2 * h i p p' r)
      (fun p _ ↦ ContDiff.sum fun p' _ ↦ hsq.mul (hhc i p p'))
      fun p _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
        (f := fun p' r ↦ r ^ 2 * h i p p' r) (fun p' _ ↦ hsq.mul (hhc i p p'))
        fun p' _ ↦ hpow.mul_pow hsq (hhc i p p') (hterm i p p')
  have hfun : (fun r ↦ ∑ i, ∑ p, ∑ p', r ^ 2 * h i p p' r) =
      Q.gramRadialFunction 32 (combinationFrame k l α w) (combinationFrame k' l' α' w') := by
    funext r
    rw [gramRadialFunction_combination_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  refine (hfull.congr hfun).mono fun e ↦ ?_
  set Z : Fin M → Fin M → ℝ := fun m m' ↦
    (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e with hZ
  have hZ0 (m m' : Fin M) : 0 ≤ Z m m' := by
    simp only [hZ]
    positivity
  have hbase (m m' : Fin M) : ((2 : ℕ) : ℝ) / 32 + σ m m' =
      2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 := by
    simp only [hσ]
    push_cast
    ring
  calc ∑ i, ∑ p, ∑ p', (32 : ℝ) ^ 2 * (X i p * X' i p') * (((2 : ℕ) : ℝ) / 32 + σ p.1 p'.1) ^ e
      = 32 ^ 2 * ∑ i, ∑ p, ∑ p', X i p * X' i p' * Z p.1 p'.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p' _ ↦ ?_
        rw [hbase]
        ring
    _ ≤ 32 ^ 2 * (3 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') *
          ∑ m, ∑ m', qw m * qw m' * Z m m') :=
        mul_le_mul_of_nonneg_left (sum_sum_sum_weight_le X X' Z qw
          (Q.gramTermWeight_nonneg k l α w) (Q.gramTermWeight_nonneg k' l' α' w') hZ0
          (fun i m ↦ Q.sum_gramTermWeight_le k l α w hqw i m)
          (fun i m ↦ Q.sum_gramTermWeight_le k' l' α' w' hqw i m)) (by positivity)
    _ = _ := by
        simp only [hZ]
        ring

/-! ### The rule -/

/-- **Quadrature of the Gram entries from node values.** For an expansion with radial Dirichlet
families and two combinations of Bessel fields, the pairing `∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫` lies in
`[2π (c - ε), 2π (c + ε)]` for the value `c` and the error budget `ε` of a valid Hermite rule
with `P` panels applied to the radial integrand, for node values `y` within `e` of the radial
integrand and bounds `B`, `D` of its derivatives of order `2n` and `1` on the panels. -/
theorem integral_ball_gram_combination_mem (hD : Q.RadialDirichlet) {n : ℕ}
    (q : HermiteRule n) (hq : q.Valid) {P : ℕ} (hP : 0 < P)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ) (B D : ℕ → ℝ)
    (hB : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |iteratedDeriv (2 * n) (Q.gramRadialFunction 32 (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤ B p)
    (hDb : ∀ p < P, ∀ x ∈ Icc (panelPoint 0 32 P p) (panelPoint 0 32 P (p + 1)),
      |deriv (Q.gramRadialFunction 32 (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤ D p)
    (y e : ℕ → Fin n → ℝ)
    (hy : ∀ p < P, ∀ i, |Q.gramRadialFunction 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (q.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    ∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫ ∈
      Icc (2 * π * (ballQuadratureValue q 32 P y - ballQuadratureError q 32 P B D e))
        (2 * π * (ballQuadratureValue q 32 P y + ballQuadratureError q 32 P B D e)) := by
  rw [Q.integral_ball_gram_combination_eq hD hPa w hPa' w']
  have hc := q.abs_integral_sub_composite_le hq
    (Q.contDiff_gramRadialFunction_combination k l α w k' l' α' w')
    (by norm_num : (0 : ℝ) < 32) hP B D hB hDb y e hy
  simp only [sub_zero] at hc
  have h' := abs_le.mp hc
  have hpi : 0 ≤ 2 * π := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi

end Expansion

namespace Forcing

/-! ### The budgets of an expansion -/

/-- **The facts about an expansion** that the Gram matrix of the fields `Q ψ` on `B(0, 32)`
needs, for pairs of modes whose rates add up to at most `R` and the rule with `P` panels: the
radial families vanish at the boundary, `qw m` bounds the sums `∑ₙ |q_{smn}|` of the six entries,
the double sums `∑ₘ ∑ₘ' qₘ qₘ' (2 / 32 + R + (2m + 2) π / 64 + (2m' + 2) π / 64) ^ k` of order `1`
and `64` are at most `K₁` and `K`, and `c` bounds the remainder constant of the rule for these
two numbers. All modes below the cut `100` have `R = 25 / 2`. -/
structure GramBudgets {M L : ℕ} (Q : Expansion M L) (R : ℝ) (qw : Fin M → ℝ) (K₁ K : ℝ)
    (P : ℕ) (c : ℝ) : Prop where
  /-- The radial families vanish at the boundary of the ball. -/
  dirichlet : Q.RadialDirichlet
  /-- The bound of the sums of two rates is not negative. -/
  rate_nonneg : 0 ≤ R
  /-- The row budgets of the six entries. -/
  row : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ qw m
  /-- The double sum of order `1`. -/
  slope : ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
    (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ 1 ≤ K₁
  /-- The double sum of order `64`. -/
  remainder : ∑ m : Fin M, ∑ m' : Fin M, qw m * qw m' *
    (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ 64 ≤ K
  /-- The remainder constant of the rule with `P` panels. -/
  constant : (P : ℝ) * ((32 / (P : ℝ) / 2) ^ 2 * (3 * 32 ^ 2 * K₁) * (1 / 10 ^ 29) +
    (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * K) /
      ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c

/-- The weight `h wᵢ r²` of node `i` of panel `p` in the rule with `P` panels on `[0, 32]`,
`h = 32 / (2P)`, for a radial integrand `r²` times a function of `r`. -/
def gramRuleWeight (P p : ℕ) (i : Fin 32) : ℝ :=
  32 / (P : ℝ) / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 P p i ^ 2

/-- The weights of the rule are not negative. -/
theorem gramRuleWeight_nonneg (P p : ℕ) (i : Fin 32) : 0 ≤ gramRuleWeight P p i := by
  have hw : (0 : ℝ) < radialRule.weight i := by exact_mod_cast radialRule_weight_pos i
  unfold gramRuleWeight
  positivity

/-- **The error budget of the rule.** For derivative bounds `3 · 32² X K` (order `64`) and
`3 · 32² X K₁` (order `1`) on every panel, and a bound `c` of the remainder constant of the rule
with `P` panels for `K₁`, `K`, the remainder terms are at most `X c`. -/
theorem ballQuadratureError_le_of_constant {P : ℕ} {K₁ K c X : ℝ} (hX : 0 ≤ X) (hK₁ : 0 ≤ K₁)
    (hK : 0 ≤ K)
    (hc : (P : ℝ) * ((32 / (P : ℝ) / 2) ^ 2 * (3 * 32 ^ 2 * K₁) * (1 / 10 ^ 29) +
      (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * K) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c) (e : ℕ → Fin 32 → ℝ) :
    ballQuadratureError radialRule 32 P (fun _ ↦ 3 * 32 ^ 2 * X * K)
        (fun _ ↦ 3 * 32 ^ 2 * X * K₁) e ≤
      ∑ p ∈ range P, 32 / (P : ℝ) / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + X * c := by
  unfold ballQuadratureError
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
    push_cast at h
    exact h
  have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
    push_cast at h
    exact h
  calc (P : ℝ) * ((32 / (P : ℝ) / 2) ^ 2 * (3 * 32 ^ 2 * X * K₁) * radialRule.slopeMass +
        (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * (3 * 32 ^ 2 * X * K /
          ((2 * 32).factorial : ℝ) * radialRule.nodalSquareIntegral))
      ≤ (P : ℝ) * ((32 / (P : ℝ) / 2) ^ 2 * (3 * 32 ^ 2 * X * K₁) * (1 / 10 ^ 29) +
        (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * (3 * 32 ^ 2 * X * K /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by
        gcongr
    _ = X * ((P : ℝ) * ((32 / (P : ℝ) / 2) ^ 2 * (3 * 32 ^ 2 * K₁) * (1 / 10 ^ 29) +
        (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * ((3 * 32 ^ 2 * K) /
          ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by ring
    _ ≤ X * c := mul_le_mul_of_nonneg_left hc hX

namespace GramBudgets

variable {M L : ℕ} {Q : Expansion M L} {R : ℝ} {qw : Fin M → ℝ} {K₁ K : ℝ} {P : ℕ} {c : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The row budgets are not negative. -/
theorem qw_nonneg (hQ : GramBudgets Q R qw K₁ K P c) (m : Fin M) : 0 ≤ qw m :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hQ.row 0 m)

/-- Every term of the double sums is not negative. -/
theorem term_nonneg (hQ : GramBudgets Q R qw K₁ K P c) (e : ℕ) (m m' : Fin M) :
    0 ≤ qw m * qw m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e := by
  have h1 := hQ.qw_nonneg m
  have h2 := hQ.qw_nonneg m'
  have h3 := hQ.rate_nonneg
  positivity

/-- The budget of order `1` is not negative. -/
theorem slope_nonneg (hQ : GramBudgets Q R qw K₁ K P c) : 0 ≤ K₁ :=
  (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun m' _ ↦ hQ.term_nonneg 1 m m').trans
    hQ.slope

/-- The budget of order `64` is not negative. -/
theorem remainder_nonneg (hQ : GramBudgets Q R qw K₁ K P c) : 0 ≤ K :=
  (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun m' _ ↦ hQ.term_nonneg 64 m m').trans
    hQ.remainder

/-- The remainder constant is not negative. -/
theorem constant_nonneg (hQ : GramBudgets Q R qw K₁ K P c) : 0 ≤ c := by
  have h1 := hQ.slope_nonneg
  have h2 := hQ.remainder_nonneg
  exact le_trans (by positivity) hQ.constant

/-- **The derivatives of the Gram integrand from the budgets.** For two combinations whose
modes have rates that add up to at most `R` in every pair, the derivative of order `64` of the
radial integrand is at most `3 · 32² A A' K` and the first derivative at most `3 · 32² A A' K₁`
on `[0, 32]`. -/
theorem abs_iteratedDeriv_le (hQ : GramBudgets Q R qw K₁ K P c) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) (k' : κ → ModeKind) (l' : κ → ℕ) (α' w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 32) :
    |iteratedDeriv 64 (Q.gramRadialFunction 32 (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') * K ∧
      |deriv (Q.gramRadialFunction 32 (combinationFrame k l α w)
        (combinationFrame k' l' α' w')) x| ≤
        3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') * K₁ := by
  have h := Q.iteratedDerivBoundOn_gramRadialFunction k l α w k' l' α' w' hQ.rate_nonneg hR
    hQ.row
  have hA : 0 ≤ 3 * 32 ^ 2 * (gramAmplitude k l α w * gramAmplitude k' l' α' w') :=
    mul_nonneg (by norm_num) (mul_nonneg (gramAmplitude_nonneg _ _ _ _)
      (gramAmplitude_nonneg _ _ _ _))
  refine ⟨(h 64 x hx).trans (mul_le_mul_of_nonneg_left hQ.remainder hA), ?_⟩
  rw [← iteratedDeriv_one]
  exact (h 1 x hx).trans (mul_le_mul_of_nonneg_left hQ.slope hA)

/-- **The quadrature of the Gram entries from the budgets.** For an expansion with budgets, two
combinations of Bessel fields whose rates add up to at most `R` in every pair, and node values
`y` within `e` of the radial integrand at the nodes of the rule with `P` panels, the pairing
`∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫` differs from `2π` times the rule value by at most `2π` times the sum
of the node part and `A A' c`, with the amplitudes `A`, `A'` of the two combinations. -/
theorem abs_integral_ball_sub_le (hQ : GramBudgets Q R qw K₁ K P c) (hP : 0 < P)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < P, ∀ i, |Q.gramRadialFunction 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 P y| ≤
      2 * π * (∑ p ∈ range P, 32 / (P : ℝ) / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have hmem := Q.integral_ball_gram_combination_mem hQ.dirichlet radialRule radialRule_valid hP
    hPa w hPa' w' _ _
    (fun p hp x hx ↦ (hQ.abs_iteratedDeriv_le k l α w k' l' α' w' hR
      (mem_Icc_of_mem_panel hp hx)).1)
    (fun p hp x hx ↦ (hQ.abs_iteratedDeriv_le k l α w k' l' α' w' hR
      (mem_Icc_of_mem_panel hp hx)).2) y e hy
  have herr := mul_le_mul_of_nonneg_left (ballQuadratureError_le_of_constant
    (mul_nonneg (gramAmplitude_nonneg k l α w) (gramAmplitude_nonneg k' l' α' w'))
    hQ.slope_nonneg hQ.remainder_nonneg hQ.constant e) (by positivity : (0 : ℝ) ≤ 2 * π)
  obtain ⟨h1, h2⟩ := hmem
  rw [mul_sub] at h1
  rw [mul_add] at h2
  have h1' := le_trans (sub_le_sub le_rfl herr) h1
  have h2' := le_trans h2 (add_le_add le_rfl herr)
  rw [abs_le]
  constructor <;> linarith

/-- **The Gram entries from the angular pairing at the nodes.** For an expansion with budgets,
two combinations of Bessel fields whose rates add up to at most `R` in every pair, and numbers
`X p i` within `ε p i` of the angular pairing at node `i` of panel `p` of the rule with `P`
panels,

`|∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ - 2π ∑ₚ ∑ᵢ gramRuleWeight · X| ≤ 2π (∑ₚ ∑ᵢ gramRuleWeight · ε + A A' c)`.

The first term is the error of the nodes and the second the remainder of the rule. -/
theorem abs_integral_ball_sub_pairing_le (hQ : GramBudgets Q R qw K₁ K P c) (hP : 0 < P)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    (X ε : ℕ → Fin 32 → ℝ)
    (hX : ∀ p < P, ∀ i, |Q.gramAngularPairing 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 P p i) - X p i| ≤ ε p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * X p i| ≤
      2 * π * (∑ p ∈ range P, ∑ i, gramRuleWeight P p i * ε p i +
        gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have habs (i : Fin 32) : |(radialRule.weight i : ℝ)| = radialRule.weight i :=
    abs_of_pos (by exact_mod_cast radialRule_weight_pos i)
  have hnode : ∀ p < P, ∀ i, |Q.gramRadialFunction 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 P p i) -
        radialRule.panelNode 0 32 P p i ^ 2 * X p i| ≤
      radialRule.panelNode 0 32 P p i ^ 2 * ε p i := by
    intro p hp i
    rw [Expansion.gramRadialFunction, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hX p hp i) (sq_nonneg _)
  have h := hQ.abs_integral_ball_sub_le hP hPa w hPa' w' hR
    (fun p i ↦ radialRule.panelNode 0 32 P p i ^ 2 * X p i)
    (fun p i ↦ radialRule.panelNode 0 32 P p i ^ 2 * ε p i) hnode
  have hV : ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * X p i =
      ballQuadratureValue radialRule 32 P
        (fun p i ↦ radialRule.panelNode 0 32 P p i ^ 2 * X p i) := by
    unfold ballQuadratureValue gramRuleWeight
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hE : ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * ε p i =
      ∑ p ∈ range P, 32 / (P : ℝ) / 2 * ∑ i, |(radialRule.weight i : ℝ)| *
        (radialRule.panelNode 0 32 P p i ^ 2 * ε p i) := by
    unfold gramRuleWeight
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [habs]; ring
  rw [hV, hE]
  exact h

end GramBudgets

/-! ### Other weights at the nodes -/

/-- A double sum over panels and nodes changes by at most `P n δ T` when its weights change by
at most `δ` and its values are at most `T` in absolute value. -/
theorem abs_sum_sum_mul_sub_le {P n : ℕ} (g cw X : ℕ → Fin n → ℝ) {δ T : ℝ}
    (hcw : ∀ p < P, ∀ i, |g p i - cw p i| ≤ δ) (hT : ∀ p < P, ∀ i, |X p i| ≤ T) :
    |∑ p ∈ range P, ∑ i, g p i * X p i - ∑ p ∈ range P, ∑ i, cw p i * X p i| ≤
      (P : ℝ) * (n : ℝ) * (δ * T) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ p ∈ range P, (∑ i, g p i * X p i - ∑ i, cw p i * X p i)|
      ≤ ∑ _p ∈ range P, ∑ _i : Fin n, δ * T := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hcw p (Finset.mem_range.mp hp) i) (hT p (Finset.mem_range.mp hp) i)
          (abs_nonneg _) ((abs_nonneg _).trans (hcw p (Finset.mem_range.mp hp) i))
    _ = (P : ℝ) * (n : ℝ) * (δ * T) := by
        simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- A double sum over panels and nodes with nonnegative values does not decrease when each
weight `g` is replaced by `cw + δ`, for weights `cw` within `δ` of `g`. -/
theorem sum_sum_mul_le_of_abs_sub_le {P n : ℕ} (g cw ε : ℕ → Fin n → ℝ) {δ : ℝ}
    (hcw : ∀ p < P, ∀ i, |g p i - cw p i| ≤ δ) (hε : ∀ p < P, ∀ i, 0 ≤ ε p i) :
    ∑ p ∈ range P, ∑ i, g p i * ε p i ≤ ∑ p ∈ range P, ∑ i, (cw p i + δ) * ε p i :=
  Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right
      (by linarith [(abs_le.mp (hcw p (Finset.mem_range.mp hp) i)).2])
      (hε p (Finset.mem_range.mp hp) i)

namespace GramBudgets

variable {M L : ℕ} {Q : Expansion M L} {R : ℝ} {qw : Fin M → ℝ} {K₁ K : ℝ} {P : ℕ} {c : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The Gram entries from the angular pairing at the nodes, with other weights.** Under the
hypotheses of `abs_integral_ball_sub_pairing_le`, let the weights `cw p i` be within `δ` of the
weights of the rule and let `|X p i| ≤ T`. Then

`|∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ - 2π ∑ₚ ∑ᵢ cw · X| ≤ 2π (∑ₚ ∑ᵢ (cw + δ) ε + 32 P δ T + A A' c)`.

Integer weights on a grid are the case that a kernel computation uses. -/
theorem abs_integral_ball_sub_weighted_le (hQ : GramBudgets Q R qw K₁ K P c) (hP : 0 < P)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    (X ε : ℕ → Fin 32 → ℝ)
    (hX : ∀ p < P, ∀ i, |Q.gramAngularPairing 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 P p i) - X p i| ≤ ε p i)
    (cw : ℕ → Fin 32 → ℝ) {δ T : ℝ}
    (hcw : ∀ p < P, ∀ i, |gramRuleWeight P p i - cw p i| ≤ δ)
    (hT : ∀ p < P, ∀ i, |X p i| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ∑ p ∈ range P, ∑ i, cw p i * X p i| ≤
      2 * π * (∑ p ∈ range P, ∑ i, (cw p i + δ) * ε p i + (P : ℝ) * 32 * (δ * T) +
        gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have h := hQ.abs_integral_ball_sub_pairing_le hP hPa w hPa' w' hR X ε hX
  have h1 := abs_sum_sum_mul_sub_le (P := P) (gramRuleWeight P) cw X hcw hT
  have h2 := sum_sum_mul_le_of_abs_sub_le (P := P) (gramRuleWeight P) cw ε hcw
    fun p hp i ↦ (abs_nonneg _).trans (hX p hp i)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have h1' : |2 * π * ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * X p i -
      2 * π * ∑ p ∈ range P, ∑ i, cw p i * X p i| ≤ 2 * π * ((P : ℝ) * 32 * (δ * T)) := by
    rw [← mul_sub, abs_mul, abs_of_pos hpi]
    refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) hpi.le
    push_cast
    ring
  have h2' := mul_le_mul_of_nonneg_left h2 hpi.le
  have htri := abs_sub_le
    (∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫)
    (2 * π * ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * X p i)
    (2 * π * ∑ p ∈ range P, ∑ i, cw p i * X p i)
  linarith

end GramBudgets

/-! ### Combinations of the modes of a sector -/

/-- The bound `∑ₐ |wₐ| κₐ āₐ √(lₐ + 1)` of the amplitude of the combination with weights `w` of
the modes of a sector, from the frame weights `κ`, the amplitude bounds `ā` and the degrees of
the sector. -/
def sectorAmplitude {N : ℕ} (𝒮 : Sector N) (w : Fin N → ℝ) : ℝ :=
  ∑ a, |w a| * (𝒮.kappa a * (𝒮.amp a : ℝ) * √((𝒮.degree a : ℝ) + 1))

/-- The amplitude of a combination of the modes of a valid sector is at most
`sectorAmplitude`. -/
theorem gramAmplitude_le_sector {N : ℕ} {𝒮 : Sector N} (h𝒮 : 𝒮.Valid) (w : Fin N → ℝ) :
    gramAmplitude 𝒮.kind 𝒮.degree 𝒮.root w ≤ sectorAmplitude 𝒮 w := by
  refine (gramAmplitude_le h𝒮.basisParameters w).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h := h𝒮.amp_le a
  rw [abs_of_nonneg (h𝒮.kappa_nonneg a)] at h
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

/-- **The Gram entry of two combinations of the modes of a sector.** For an expansion with
budgets for all pairs of modes (`R = 25 / 2`), a valid sector of ball modes, two vectors of
weights `w`, `w'` over its modes, and numbers `X p i` within `ε p i` of the angular pairing of
the two combinations at the nodes of the rule with `P` panels,

`|∫_{B(0,32)} ⟪Q ψ_w, Q ψ_w'⟫ - 2π ∑ₚ ∑ᵢ gramRuleWeight · X| ≤
  2π (∑ₚ ∑ᵢ gramRuleWeight · ε + Ā_w Ā_w' c)`,

with `ψ_w = ∑ₐ wₐ ψₐ` and the amplitude bounds `Ā = sectorAmplitude` of the sector. A family of
fields is a family of weight vectors, and this is the entry of its Gram matrix for each pair. -/
theorem abs_sector_gram_sub_le {M L N P : ℕ} {Q : Expansion M L} {qw : Fin M → ℝ}
    {K₁ K c : ℝ} (hQ : GramBudgets Q (25 / 2) qw K₁ K P c) (hP : 0 < P) {𝒮 : Sector N}
    (h𝒮 : 𝒮.Valid) (w w' : Fin N → ℝ) (X ε : ℕ → Fin 32 → ℝ)
    (hX : ∀ p < P, ∀ i, |Q.gramAngularPairing 32 (combinationFrame 𝒮.kind 𝒮.degree 𝒮.root w)
      (combinationFrame 𝒮.kind 𝒮.degree 𝒮.root w') (radialRule.panelNode 0 32 P p i) -
        X p i| ≤ ε p i) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • 𝒮.basis a x), Q.operator 32 x (∑ a, w' a • 𝒮.basis a x)⟫) -
        2 * π * ∑ p ∈ range P, ∑ i, gramRuleWeight P p i * X p i| ≤
      2 * π * (∑ p ∈ range P, ∑ i, gramRuleWeight P p i * ε p i +
        sectorAmplitude 𝒮 w * sectorAmplitude 𝒮 w' * c) := by
  have h := hQ.abs_integral_ball_sub_pairing_le hP h𝒮.basisParameters w h𝒮.basisParameters w'
    (fun a b ↦ by linarith [h𝒮.rate_le a, h𝒮.rate_le b]) X ε hX
  have hA := gramAmplitude_le_sector h𝒮 w
  have hA' := gramAmplitude_le_sector h𝒮 w'
  have hAA : gramAmplitude 𝒮.kind 𝒮.degree 𝒮.root w * gramAmplitude 𝒮.kind 𝒮.degree 𝒮.root w' *
      c ≤ sectorAmplitude 𝒮 w * sectorAmplitude 𝒮 w' * c :=
    mul_le_mul_of_nonneg_right (mul_le_mul hA hA' (gramAmplitude_nonneg _ _ _ _)
      ((gramAmplitude_nonneg _ _ _ _).trans hA)) hQ.constant_nonneg
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

/-! ### Budgets from a table of row budgets -/

/-- The numerator `r + 3927 (m + 1)` of the bound `rateNat r m / 40000` of
`ρ₀ + (2m + 2) π / 64` for a base rate `ρ₀ ≤ r / 40000`, by `π < 3927 / 1250`. -/
def rateNat (r m : ℕ) : ℕ := Nat.add r (Nat.mul 3927 (Nat.succ m))

/-- `∑ₘ ∑ₘ' tₘ tₘ' (x_m + x_m') ^ e` in natural numbers, for a table `T` of row budgets and
`x_m = rateNat r m`. -/
def tableWeightNat (T : List ℕ) (r e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (tableSum (fun m' t' ↦
    Nat.mul t' (Nat.pow (Nat.add (rateNat r m) (rateNat r m')) e)) T 0)) T 0

/-- The budget `tₘ / 2 ^ 40` of the radial mode `m` of a table in units of `2 ^ (-40)`. -/
def tableBudget (T : List ℕ) (m : ℕ) : ℝ := (T.getD m 0 : ℝ) / 2 ^ 40

/-- The numerator of a rate as a real number. -/
theorem rateNat_cast (r m : ℕ) : (rateNat r m : ℝ) = (r : ℝ) + 3927 * ((m : ℝ) + 1) := by
  change ((r + 3927 * (m + 1) : ℕ) : ℝ) = _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- `(2m + 2) π / 64 ≤ 3927 (m + 1) / 40000`, by `π < 3927 / 1250`. -/
theorem radialRate_le (m : ℕ) :
    (2 * (m : ℝ) + 2) * π / 64 ≤ 3927 * ((m : ℝ) + 1) / 40000 := by
  have hpi := Real.pi_lt_d4
  have h1 : (2 * (m : ℝ) + 2) * π ≤ (2 * (m : ℝ) + 2) * (3927 / 1250) :=
    mul_le_mul_of_nonneg_left (by have := hpi; norm_num at this ⊢; linarith) (by positivity)
  linarith

/-- **The double sums from a table.** For a table `T` of `M` row budgets in units of
`2 ^ (-40)` and a bound `2 / 32 + R ≤ 2 r / 40000` of the base rate, the double sum of order `e`
of the derivative bounds of the Gram integrand is at most the natural sum `tableWeightNat T r e`
over `2 ^ 80 · 40000 ^ e`. -/
theorem tableWeight_le {T : List ℕ} {M : ℕ} (hT : T.length = M) {r : ℕ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 2 / 32 + R ≤ 2 * (r : ℝ) / 40000) (e : ℕ) :
    ∑ m : Fin M, ∑ m' : Fin M, tableBudget T m * tableBudget T m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e ≤
      (tableWeightNat T r e : ℝ) / (2 ^ 80 * 40000 ^ e) := by
  have hterm (m m' : ℕ) : tableBudget T m * tableBudget T m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e ≤
      (T.getD m 0 : ℝ) * ((T.getD m' 0 : ℝ) *
        ((rateNat r m : ℝ) + rateNat r m') ^ e) / (2 ^ 80 * 40000 ^ e) := by
    have h0 : 0 ≤ 2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 := by
      positivity
    have h1 : 2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64 ≤
        ((rateNat r m : ℝ) + rateNat r m') / 40000 := by
      rw [rateNat_cast, rateNat_cast]
      have a := radialRate_le m
      have b := radialRate_le m'
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold tableBudget
    calc (T.getD m 0 : ℝ) / 2 ^ 40 * ((T.getD m' 0 : ℝ) / 2 ^ 40) *
          (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e
        ≤ (T.getD m 0 : ℝ) / 2 ^ 40 * ((T.getD m' 0 : ℝ) / 2 ^ 40) *
          (((rateNat r m : ℝ) + rateNat r m') ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by
          field_simp
  calc _ ≤ ∑ m ∈ range M, ∑ m' ∈ range M,
        (T.getD m 0 : ℝ) * ((T.getD m' 0 : ℝ) *
          ((rateNat r m : ℝ) + rateNat r m') ^ e) / (2 ^ 80 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ m' : Fin M, tableBudget T m * tableBudget T m' *
          (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e) M]
        refine sum_le_sum fun m _ ↦ ?_
        rw [Fin.sum_univ_eq_sum_range (fun m' ↦ tableBudget T m * tableBudget T m' *
          (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e) M]
        exact sum_le_sum fun m' _ ↦ hterm m m'
    _ = (tableWeightNat T r e : ℝ) / (2 ^ 80 * 40000 ^ e) := by
        unfold tableWeightNat
        simp only [tableSum_eq, hT, zero_add, Nat.mul_eq, Nat.pow_eq, Nat.add_eq]
        push_cast
        rw [sum_div]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [mul_sum, sum_div]

/-- **A double sum from a natural-number check.** If `tableWeightNat T r e ≤ B · 2 ^ 80 ·
40000 ^ e`, the double sum of order `e` of the derivative bounds of the Gram integrand, with
the row budgets of the table `T` and base rates `2 / 32 + R ≤ 2 r / 40000`, is at most `B`. -/
theorem tableWeight_le_of_nat {T : List ℕ} {M : ℕ} (hT : T.length = M) {r : ℕ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : 2 / 32 + R ≤ 2 * (r : ℝ) / 40000) {e B : ℕ}
    (h : tableWeightNat T r e ≤ B * 2 ^ 80 * 40000 ^ e) :
    ∑ m : Fin M, ∑ m' : Fin M, tableBudget T m * tableBudget T m' *
      (2 / 32 + R + (2 * (m : ℝ) + 2) * π / 64 + (2 * (m' : ℝ) + 2) * π / 64) ^ e ≤ (B : ℝ) := by
  refine (tableWeight_le hT hR0 hR e).trans ?_
  have h' : (tableWeightNat T r e : ℝ) ≤ (B : ℝ) * 2 ^ 80 * 40000 ^ e := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **The row budgets from a table check.** If the coefficients of an expansion of size
`300 × 150` are the numerators of the rows `rows` over `2 ^ 128`, and for every entry and every
radial mode the absolute row sum is at most `tₘ · 2 ^ 88` for a table `T` of `300` budgets `tₘ`,
then `∑ₙ |q_{smn}| ≤ tₘ / 2 ^ 40` for the six entries. -/
theorem sum_abs_coefficient_le_tableBudget {Q : Expansion 300 150} {rows : Fin 6 → List ℕ}
    (hrows : RowsOf Q rows) {T : List ℕ} (hT : T.length = 300)
    (hcheck : ∀ s : Fin 6,
      tableAll (fun m t ↦ Nat.ble (rowAbsSum (rows s) m) (t * 2 ^ 88)) T 0 = true)
    (s : Fin 6) (m : Fin 300) :
    ∑ n, |Q.coefficient s m n| ≤ tableBudget T m := by
  have hchk := tableAll_spec (hcheck s) (j := m) (by rw [hT]; exact m.isLt)
  rw [zero_add, Nat.ble_eq] at hchk
  have h1 : (rowAbsSum (rows s) m : ℝ) ≤ (T.getD m 0 : ℝ) * 2 ^ 88 := by exact_mod_cast hchk
  rw [rowAbsSum_eq] at h1
  calc ∑ n : Fin 150, |Q.coefficient s m n|
      = ∑ n : Fin 150, |(numerator (rows s) m n : ℝ)| / 2 ^ 128 := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hrows.coefficient s m n, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    _ = (∑ n ∈ range 150, |(numerator (rows s) m n : ℝ)|) / 2 ^ 128 := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ |(numerator (rows s) m n : ℝ)| / 2 ^ 128) 150,
          sum_div]
    _ ≤ (T.getD m 0 : ℝ) * 2 ^ 88 / 2 ^ 128 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = tableBudget T m := by
        unfold tableBudget
        ring

/-! ### Level 8's numbers are an instance -/

/-- Level 8's numerator of a rate is the case of the base `251250`. -/
theorem gramRateNat_eq (m : ℕ) : gramRateNat m = rateNat 251250 m :=
  rfl

/-- Level 8's double sum in natural numbers is the case of its table and the base `251250`. -/
theorem gramWeightNat_eq (e : ℕ) : gramWeightNat e = tableWeightNat gramQTable 251250 e :=
  rfl

/-- Level 8's budget of a radial mode is the budget of its table. -/
theorem gramQBudget_eq (m : ℕ) : gramQBudget m = tableBudget gramQTable m :=
  rfl

/-- **Level 8's budgets of the March matrix** are an instance: the row budgets `gramQBudget`,
the double sums `2400` and `1.7 · 10 ^ 109` for rates up to `25 / 4` each, and the remainder
constant `2 ^ (-64)` of the rule with `40` panels. -/
theorem gramBudgets_ofMarch_published :
    GramBudgets (Expansion.ofMarch publishedCompensation) (2 * (25 / 4))
      (fun m ↦ gramQBudget m) 2400 (17 * 10 ^ 108) 40 (1 / 2 ^ 64) where
  dirichlet := Expansion.radialDirichlet_ofMarch _
  rate_nonneg := by norm_num
  row := fun s m ↦ sum_abs_publishedCompensation_coefficient_le s m
  slope := gramWeight_one_le
  remainder := gramWeight_64_le
  constant := by simpa only [Nat.cast_ofNat] using gram_remainder_constant_le

variable {M L : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Level 8's `iteratedDerivBoundOn_gramRadialFunction` is the case of the March expansion and
`R = 2ρ`. The type is that of level 8's theorem. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.iteratedDerivBoundOn_gramRadialFunction := by
  intro ι κ _ _ M L C k l α w k' l' α' w' ρ hρ0 hρ hρ' qw hqw
  exact ((Expansion.ofMarch C).iteratedDerivBoundOn_gramRadialFunction k l α w k' l' α' w'
      (R := 2 * ρ) (by positivity) (fun a b ↦ by linarith [hρ a, hρ' b]) hqw).congr
        (funext (Expansion.ofMarch_gramRadialFunction C _ _))

/-- Level 8's `integral_ball_gram_combination_mem` is the case of the March expansion. The type
is that of level 8's theorem. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.integral_ball_gram_combination_mem := by
  intro ι κ _ _ M L C n q hq P hP k l α hPa w k' l' α' hPa' w' B D hB hD y e hy
  have hf := funext (Expansion.ofMarch_gramRadialFunction C (combinationFrame k l α w)
    (combinationFrame k' l' α' w'))
  have h := (Expansion.ofMarch C).integral_ball_gram_combination_mem
    (Expansion.radialDirichlet_ofMarch C) q hq hP hPa w hPa' w' B D
    (by rw [hf]; exact hB) (by rw [hf]; exact hD) y e (by rw [hf]; exact hy)
  simpa only [Expansion.ofMarch_operator] using h

/-- Level 8's `abs_integral_ball_gram_combination_sub_le'` for the March matrix is the case of
its budgets. The type is that of level 8's theorem. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.abs_integral_ball_gram_combination_sub_le' := by
  intro ι κ _ _ k l α hPa hr w k' l' α' hPa' hr' w' y e hy
  have hf := funext (Expansion.ofMarch_gramRadialFunction publishedCompensation
    (combinationFrame k l α w) (combinationFrame k' l' α' w'))
  have h := gramBudgets_ofMarch_published.abs_integral_ball_sub_le (by norm_num) hPa w hPa' w'
    (fun a b ↦ by linarith [hr a, hr' b]) y e (by rw [hf]; exact hy)
  simpa only [Expansion.ofMarch_operator, Nat.cast_ofNat, mul_one_div] using h

end Forcing

end NavierStokes.Nonuniqueness.Exact
