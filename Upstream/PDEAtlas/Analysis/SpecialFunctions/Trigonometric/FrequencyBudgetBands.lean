/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.FrequencyBudgetRows
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.BandIndex
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Band lists of series of trigonometric sums

## Motivation

A table in two angles `β` and `θ` is a finite sum of terms: a trigonometric sum `z` of low
degree in `β`, times a series over columns `l` of data sums `∑_k a k l · κ_k (β)` of
trigonometric sums `κ_k`, against fixed rows `R_l` in `θ`. Which band list is a frequency
budget in `β` of the row in `θ` of such a term, and how does a kernel compute it in rational
numbers from natural weights and masses?

## The idea

The row of a term is `∑_k (z κ_k) (β) · r_k` with the fixed rows `r_k = ∑_l a k l · R_l`. The
product `z κ_k` is a trigonometric sum of degree at most `dg k + e` with the bound `c W_k`
(`IsTrigSumLE.mul`), and a degree may be raised to the exponent `b Δ` of its band,
`b = bandIndex Δ (dg k + e)`. So the row `(z κ_k) (β) · r_k` has the budget
`(∑_q |r_k q|) c W_k X^(b Δ)` (`HasFrequencyBudget.hasRowBudget_mul_const`), and
`∑_q |r_k q| ≤ ∑_l |a k l| ∑_q |R_l q|` by the triangle inequality and an exchange of the two
sums. Budgets of rows add, and the monomials are grouped by band
(`sum_monomial_mul_eq_sum_range`): the term has a budget whose mass at the exponent `b Δ` is
the sum of `(∑_q |r_k q|) c W_k` over the `k` of the band `b`. A band list whose entries are
at least these sums is a budget of the term (`coeff_sum_monomial_le_coeff_bandPoly`).

For the numbers the band sums are a rational program, `termBands`: with natural weights `W k`,
natural masses `mass k` over a common denominator `2 ^ p` and a rational bound `c`, the entry
`b` is `c (∑_{k in the band b} W k · mass k) / 2 ^ p`, one sum of natural numbers for each
band. A list of terms has the entrywise sum of the band lists of its terms (`bandAdd`).

## Main results

* `bandIndex_eq_ceilDiv` (all `Δ` and `k`): the band index is Mathlib's `k ⌈/⌉ Δ` on `ℕ`.
* `isTrigSumLE_real_sin`, `isTrigSumLE_real_cos`, `isTrigSumLE_sin_sq`,
  `isTrigSumLE_sin_mul_cos`, `isTrigSumLE_sin_mul_cos_pow_three` (scope: these five
  functions), `isTrigSumLE_const_mul_cos`, `isTrigSumLE_const_mul_sin` (all real coefficients,
  all real frequencies that are natural numbers, all degrees from the frequency on),
  `IsTrigSumLE.neg` (all trigonometric sums), `IsTrigSumLE.hasFrequencyBudget_bandPoly` (all
  trigonometric sums, all band widths `Δ > 0`, all rational bounds): the band list of one
  trigonometric sum.
* `HasRowBudget.hasFrequencyBudget_laurentCos`, `HasRowBudget.hasFrequencyBudget_laurentSin`
  (all rows with a budget on `2T + 1` slots, all `θ`): the cosine and the sine series in a
  second angle `θ` of the row have the budget of the row.
* `getD_bandAdd` (all band lists): the entries of a sum of band lists.
* `sum_abs_sum_mul_le_sum_abs_mul_sum_abs` (all finite families of real rows on a finite set
  of slots), `sum_monomial_mul_eq_sum_range` (all finite families of monomials over a
  semiring, all band widths).
* `hasRowBudget_bandPoly_sum_mul` (all finite families of trigonometric sums and of fixed
  rows, all `Δ > 0`, all band lists): the row `∑_i g_i (x) · r_i q` has the budget of every
  band list whose entries are at least the masses of the bands.
* `hasRowBudget_bandPoly_mul_sum_sum` (all terms of the form above, all `Δ > 0`, all band
  lists): one term, in bands.
* `termBands`, `length_termBands`, `getD_termBands`, `getD_termBands_of_le`,
  `cast_getD_termBands` (all natural weights, masses and degrees, all rational bounds `c`, all
  band widths): the program and its entries, as rational and as real numbers.
* `hasRowBudget_bandPoly_termBands` (all terms of the form above with natural weights and
  masses and a rational bound `c`, all `Δ > 0`): one term with the band list of the program.
* `hasRowBudget_bandPoly_list_termBands`, `getD_foldr_bandAdd_termBands`,
  `getD_foldr_bandAdd_termBands_of_le` (all lists of terms over any index type, all data,
  families of trigonometric sums with natural bounds, band widths `Δ > 0`): the series of a
  list of terms has the sum of the band lists of its terms, and the entries of that sum are
  natural numbers over a common denominator.

## Relations

`IsTrigSumLE`, `IsTrigSumLE.mul`, `mono`, `const_mul`, `congr`, `nonneg`, `isTrigSumLE_sin`,
`isTrigSumLE_cos`, `isTrigSumLE_const`, `IsTrigSumLE.hasFrequencyBudget`, `HasRowBudget`,
`HasRowBudget.add`, `mono`, `congr`, `HasRowBudget.hasFrequencyBudget_sum_mul`
(`FrequencyBudget.lean`); `laurentCos`, `laurentSin` (`TrigLaurent.lean`); `bandPoly`, `bandAdd`,
`bandSingle`, `bandPoly_bandAdd`, `bandPoly_bandSingle` (`RowExprBudget.lean`);
`hasRowBudget_zero`, `HasRowBudget.sum`, `HasFrequencyBudget.hasRowBudget_mul_const`,
`coeff_sum_monomial_le_coeff_bandPoly` (`FrequencyBudgetRows.lean`); `bandIndex`,
`le_bandIndex_mul`, `termMass`, `termMass_eq_sum` (`BandIndex.lean`).
`bandIndex_eq_ceilDiv` uses `Nat.ceilDiv_eq_add_pred_div`
(`Mathlib/Algebra/Order/Floor/Div.lean`); the four lemmas about `bandIndex` of `BandIndex.lean`
are cases of Mathlib's `ceilDiv_le_iff_le_mul`, `le_smul_ceilDiv`, `smul_ceilDiv` and of the
monotonicity of `⌈/⌉` through it; they are proved there directly, in a module that the kernel
checks of the masses import. `sum_abs_sum_mul_le_sum_abs_mul_sum_abs` is the general form of
`sum_abs_rowCombination_le` of the level (an `example` in `LeafBudgets.lean` derives it).
`hasRowBudget_bandPoly_mul_sum_sum` is
`hasRowBudget_bandPoly_sum_mul` at the trigonometric sums `z κ_k` and the rows
`∑_l a k l · R_l`, and `hasRowBudget_bandPoly_termBands` is
`hasRowBudget_bandPoly_mul_sum_sum` at the band list of the program. The users are the budgets
of the series of the stored odd fields in the paper-exact formalization of Hou, Wang and Yang
(arXiv:2509.25116v3) in BlowupZoo (`NavierStokes/Nonuniqueness/Exact/OddPrograms/`).

## What stays open

The bounds `ρ l` of the fixed rows and the masses `mass k` of the data rows are hypotheses; a
kernel check that proves them belongs to the user. The masses of one band are added in
absolute value, so cancellation between the data rows of a band is not seen. `termBands` takes
the weights as natural numbers and one power of two as the denominator of all masses.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

/-! ### The band index and Mathlib's ceiling division -/

/-- **The band index is Mathlib's ceiling division on `ℕ`**: for all `Δ` and `k`,
`bandIndex Δ k = k ⌈/⌉ Δ`. `bandIndex` is the same number written with `Nat.add`, `Nat.sub`
and `Nat.div` for the kernel programs. Through this equation `bandIndex_le_iff` is
`ceilDiv_le_iff_le_mul` and `le_bandIndex_mul` is `le_smul_ceilDiv`, up to the order of the
factors. -/
theorem bandIndex_eq_ceilDiv (Δ k : ℕ) : bandIndex Δ k = k ⌈/⌉ Δ :=
  (bandIndex_eq Δ k).trans (Nat.ceilDiv_eq_add_pred_div k Δ).symm

/-! ### Trigonometric sums of low degree -/

/-- `sin` is a trigonometric sum of degree `1` with the bound `1`. -/
theorem isTrigSumLE_real_sin : IsTrigSumLE Real.sin 1 1 := by
  have hsin : ∀ x : ℝ, Real.sin x = Real.sin ((1 : ℕ) * x) := fun x ↦ by
    rw [Nat.cast_one, one_mul]
  exact (isTrigSumLE_sin 1).congr hsin

/-- `cos` is a trigonometric sum of degree `1` with the bound `1`. -/
theorem isTrigSumLE_real_cos : IsTrigSumLE Real.cos 1 1 := by
  have hcos : ∀ x : ℝ, Real.cos x = Real.cos ((1 : ℕ) * x) := fun x ↦ by
    rw [Nat.cast_one, one_mul]
  exact (isTrigSumLE_cos 1).congr hcos

/-- `sin² β = 1/2 - cos (2β) / 2` is a trigonometric sum of degree `2` with the bound `1`. -/
theorem isTrigSumLE_sin_sq : IsTrigSumLE (fun β : ℝ ↦ Real.sin β ^ 2) 2 1 := by
  have hfun : ∀ β : ℝ, Real.sin β ^ 2 = 1 / 2 + -(1 / 2) * Real.cos ((2 : ℕ) * β) :=
    fun β ↦ by
      rw [Real.sin_sq_eq_half_sub β, Nat.cast_ofNat]
      ring
  have hb : |(1 / 2 : ℝ)| + |(-(1 / 2) : ℝ)| * 1 ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  exact (((isTrigSumLE_const (1 / 2) 2).add ((isTrigSumLE_cos 2).const_mul (-(1 / 2)))).mono
    le_rfl hb).congr hfun

/-- `sin β cos β = sin (2β) / 2` is a trigonometric sum of degree `2` with the bound `1/2`. -/
theorem isTrigSumLE_sin_mul_cos :
    IsTrigSumLE (fun β : ℝ ↦ Real.sin β * Real.cos β) 2 (1 / 2) := by
  have hfun : ∀ β : ℝ, Real.sin β * Real.cos β = 1 / 2 * Real.sin ((2 : ℕ) * β) := fun β ↦ by
    rw [Nat.cast_ofNat, Real.sin_two_mul β]
    ring
  have hb : |(1 / 2 : ℝ)| * 1 = 1 / 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one]
  exact (((isTrigSumLE_sin 2).const_mul (1 / 2)).mono le_rfl (le_of_eq hb)).congr hfun

/-- **One cosine whose frequency is written as a real number.** For every real `a`, every real
`ω` that is the natural number `k`, and every `d ≥ k`: `a cos (ω β)` is a trigonometric sum of
degree at most `d` with the bound `|a|`. Mode families write a frequency as `2m + 1` or
`2m + 2` with `m` cast to `ℝ`; `isTrigSumLE_cos` has the cast of the frequency. -/
theorem isTrigSumLE_const_mul_cos (a : ℝ) {ω : ℝ} (k : ℕ) {d : ℕ} (hω : ω = k) (hk : k ≤ d) :
    IsTrigSumLE (fun β ↦ a * Real.cos (ω * β)) d |a| := by
  subst hω
  exact ((isTrigSumLE_cos k).const_mul a).mono hk (le_of_eq (mul_one _))

/-- **One sine whose frequency is written as a real number.** For every real `a`, every real
`ω` that is the natural number `k`, and every `d ≥ k`: `a sin (ω β)` is a trigonometric sum of
degree at most `d` with the bound `|a|`. -/
theorem isTrigSumLE_const_mul_sin (a : ℝ) {ω : ℝ} (k : ℕ) {d : ℕ} (hω : ω = k) (hk : k ≤ d) :
    IsTrigSumLE (fun β ↦ a * Real.sin (ω * β)) d |a| := by
  subst hω
  exact ((isTrigSumLE_sin k).const_mul a).mono hk (le_of_eq (mul_one _))

/-- `sin β cos³ β = sin 2β / 4 + sin 4β / 8` is a trigonometric sum of degree `4` with the
bound `3/8`. -/
theorem isTrigSumLE_sin_mul_cos_pow_three :
    IsTrigSumLE (fun β ↦ Real.sin β * Real.cos β ^ 3) 4 (3 / 8) := by
  have hfun : ∀ β : ℝ, Real.sin β * Real.cos β ^ 3 =
      1 / 4 * Real.sin (2 * β) + 1 / 8 * Real.sin (4 * β) := fun β ↦ by
    rw [show (4 : ℝ) * β = 2 * (2 * β) by ring, Real.sin_two_mul (2 * β), Real.sin_two_mul β,
      Real.cos_two_mul β]
    ring
  have hb : |(1 / 4 : ℝ)| + |(1 / 8 : ℝ)| ≤ 3 / 8 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    norm_num
  exact (((isTrigSumLE_const_mul_sin (1 / 4) 2 (ω := 2) (d := 4) (by norm_num)
    (by norm_num)).add (isTrigSumLE_const_mul_sin (1 / 8) 4 (ω := 4) (by norm_num)
      le_rfl)).mono le_rfl hb).congr hfun

/-- The negative of a trigonometric sum of degree at most `d` with the bound `A` is a
trigonometric sum of degree at most `d` with the same bound `A`. -/
theorem IsTrigSumLE.neg {g : ℝ → ℝ} {d : ℕ} {A : ℝ} (h : IsTrigSumLE g d A) :
    IsTrigSumLE (fun x ↦ -g x) d A := by
  have hb : |(-1 : ℝ)| * A = A := by rw [abs_neg, abs_one, one_mul]
  exact ((h.const_mul (-1)).mono le_rfl (le_of_eq hb)).congr fun x ↦ (neg_one_mul (g x)).symm

/-- **One trigonometric sum, in bands.** For `Δ > 0`, a trigonometric sum `z` of degree at most
`e` with the bound `c` and every rational number `a ≥ c`, the function `z` has the budget of
the band list with the one mass `a` in the band `bandIndex Δ e` of the exponent `e`. -/
theorem IsTrigSumLE.hasFrequencyBudget_bandPoly {z : ℝ → ℝ} {e : ℕ} {c : ℝ} {Δ : ℕ}
    (h : IsTrigSumLE z e c) (hΔ : 0 < Δ) {a : ℚ} (ha : c ≤ a) :
    HasFrequencyBudget z (bandPoly Δ (bandSingle (bandIndex Δ e) a)) := by
  rw [bandPoly_bandSingle]
  exact (h.mono (le_bandIndex_mul hΔ e) ha).hasFrequencyBudget

/-! ### The series in a second angle of a row with a budget -/

/-- **The cosine series of a row with a budget.** If the row `φ` of `2T + 1` functions has the
budget `S`, then for every `θ` the cosine series `x ↦ laurentCos T (φ x) θ` on the window `T`
has the budget `S`: the weights `cos ((q - T) θ)` are at most `1` in absolute value. For all
rows, windows, budgets and angles. -/
theorem HasRowBudget.hasFrequencyBudget_laurentCos {φ : ℝ → ℕ → ℝ} {S : Polynomial ℝ} {T : ℕ}
    (h : HasRowBudget (2 * T + 1) φ S) (θ : ℝ) :
    HasFrequencyBudget (fun x ↦ laurentCos T (φ x) θ) S :=
  (h.hasFrequencyBudget_sum_mul (w := fun q ↦ Real.cos (((q : ℝ) - T) * θ))
    fun _ _ ↦ Real.abs_cos_le_one _).congr fun _ ↦ rfl

/-- **The sine series of a row with a budget.** If the row `φ` of `2T + 1` functions has the
budget `S`, then for every `θ` the sine series `x ↦ laurentSin T (φ x) θ` on the window `T` has
the budget `S`: the weights `sin ((q - T) θ)` are at most `1` in absolute value. For all rows,
windows, budgets and angles. -/
theorem HasRowBudget.hasFrequencyBudget_laurentSin {φ : ℝ → ℕ → ℝ} {S : Polynomial ℝ} {T : ℕ}
    (h : HasRowBudget (2 * T + 1) φ S) (θ : ℝ) :
    HasFrequencyBudget (fun x ↦ laurentSin T (φ x) θ) S :=
  (h.hasFrequencyBudget_sum_mul (w := fun q ↦ Real.sin (((q : ℝ) - T) * θ))
    fun _ _ ↦ Real.abs_sin_le_one _).congr fun _ ↦ rfl

/-! ### The entries of a sum of band lists -/

/-- **The entries of a sum of band lists.** For all band lists `L`, `M` and every `b`: the
entry `b` of the entrywise sum `bandAdd L M` is the sum of the entries `b` of `L` and of `M`,
an entry past the end of a list being `0`. -/
theorem getD_bandAdd (L M : List ℚ) (b : ℕ) :
    (bandAdd L M).getD b 0 = L.getD b 0 + M.getD b 0 := by
  induction L generalizing M b with
  | nil => simp only [bandAdd, List.getD_nil, zero_add]
  | cons a L ih =>
    cases M with
    | nil => simp only [bandAdd, List.getD_nil, add_zero]
    | cons c M =>
      cases b with
      | zero => simp only [bandAdd, List.getD_cons_zero]
      | succ b => simp only [bandAdd, List.getD_cons_succ, ih]

/-! ### A finite sum of trigonometric sums times fixed rows -/

/-- **The size of a combination of rows.** For finite sets `s` and `t`, real coefficients `a i`
and real rows `R i`, the absolute values of the entries `∑_{i ∈ s} a i · R i q`, `q ∈ t`, of the
combination add up to at most `∑_{i ∈ s} |a i| ∑_{q ∈ t} |R i q|`. -/
theorem sum_abs_sum_mul_le_sum_abs_mul_sum_abs {ι ι' : Type*} (s : Finset ι) (t : Finset ι')
    (a : ι → ℝ) (R : ι → ι' → ℝ) :
    ∑ q ∈ t, |∑ i ∈ s, a i * R i q| ≤ ∑ i ∈ s, |a i| * ∑ q ∈ t, |R i q| := by
  have h1 : ∀ q ∈ t, |∑ i ∈ s, a i * R i q| ≤ ∑ i ∈ s, |a i| * |R i q| := fun q _ ↦
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ abs_mul _ _))
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [mul_sum]

/-- **Monomials grouped by band.** Let the numbers `m i`, `i ∈ t`, be below `N`. The polynomial
with the coefficient `v i` at the exponent `m i · Δ` for every `i ∈ t` is the sum over `b < N`
of the monomials `(∑_{i ∈ t, m i = b} v i) X^(b Δ)`. For all finite families, all `Δ` and all
semirings of coefficients. -/
theorem sum_monomial_mul_eq_sum_range {ι R : Type*} [Semiring R] {t : Finset ι} {m : ι → ℕ}
    {N : ℕ} (hm : ∀ i ∈ t, m i < N) (Δ : ℕ) (v : ι → R) :
    ∑ i ∈ t, Polynomial.monomial (m i * Δ) (v i) =
      ∑ b ∈ range N, Polynomial.monomial (b * Δ) (∑ i ∈ t.filter (fun i ↦ m i = b), v i) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := t) (t := range N) (g := m)
    (fun i hi ↦ mem_range.mpr (hm i hi))]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [_root_.map_sum]
  exact sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

/-- **A finite sum of trigonometric sums times fixed rows, in bands.** Let `g i`, `i ∈ t`, be
trigonometric sums of degrees at most `d i` with the bounds `A i`, let `r i` be rows of real
numbers, and let `Δ > 0`. If for every band `b` the masses `(∑_{q<n} |r i q|) · A i` of the
indices `i ∈ t` with `bandIndex Δ (d i) = b` add up to at most the entry `b` of the band list
`B`, an entry past the end of the list being `0`, then the row of the `n` entries
`∑_{i ∈ t} g i x · r i q` has the budget `bandPoly Δ B`. -/
theorem hasRowBudget_bandPoly_sum_mul {ι : Type*} {t : Finset ι} {n : ℕ} {g : ι → ℝ → ℝ}
    {d : ι → ℕ} {A : ι → ℝ} (hg : ∀ i ∈ t, IsTrigSumLE (g i) (d i) (A i)) (r : ι → ℕ → ℝ)
    {Δ : ℕ} (hΔ : 0 < Δ) {B : List ℚ}
    (hB : ∀ b, ∑ i ∈ t.filter (fun i ↦ bandIndex Δ (d i) = b),
      (∑ q ∈ range n, |r i q|) * A i ≤ ((B.getD b 0 : ℚ) : ℝ)) :
    HasRowBudget n (fun x q ↦ ∑ i ∈ t, g i x * r i q) (bandPoly Δ B) := by
  have hrow : ∀ i ∈ t, HasRowBudget n (fun x q ↦ g i x * r i q)
      (Polynomial.monomial (bandIndex Δ (d i) * Δ) ((∑ q ∈ range n, |r i q|) * A i)) := by
    intro i hi
    rw [← Polynomial.C_mul_monomial]
    exact ((hg i hi).mono (le_bandIndex_mul hΔ (d i))
      le_rfl).hasFrequencyBudget.hasRowBudget_mul_const n (r i)
  obtain ⟨N, hBN, hN⟩ : ∃ N, B.length ≤ N ∧ ∀ i ∈ t, bandIndex Δ (d i) < N :=
    ⟨max B.length (t.sup (fun i ↦ bandIndex Δ (d i)) + 1), le_max_left _ _, fun i hi ↦
      lt_of_lt_of_le (Nat.lt_add_one_of_le (Finset.le_sup (f := fun i ↦ bandIndex Δ (d i)) hi))
        (le_max_right _ _)⟩
  refine (HasRowBudget.sum hrow).mono fun k ↦ ?_
  rw [sum_monomial_mul_eq_sum_range hN Δ]
  exact coeff_sum_monomial_le_coeff_bandPoly Δ hBN (fun b _ ↦ hB b) k

/-- **One term, in bands.** Let `κ k`, `k < rows`, be trigonometric sums of degrees at most
`dg k` with the bounds `W k`, and `z` a trigonometric sum of degree at most `e` with the bound
`c`. Let `a k l` be real data, let the rows `R l`, `l : Fin L`, have absolute values that add up
to at most `ρ l` on the slots `q < n`, and let `mass k ≥ ∑_l |a k l| ρ l` for `k < rows`. If
`Δ > 0` and for every band `b` the numbers `c · W k · mass k` of the `k < rows` with
`bandIndex Δ (dg k + e) = b` add up to at most the entry `b` of the band list `B`, an entry
past the end of the list being `0`, then the row of the `n` entries
`z β · ∑_l (∑_{k<rows} a k l · κ k β) · R l q` has the budget `bandPoly Δ B`. -/
theorem hasRowBudget_bandPoly_mul_sum_sum {rows L n : ℕ} {a : ℕ → Fin L → ℝ} {κ : ℕ → ℝ → ℝ}
    {dg : ℕ → ℕ} {W : ℕ → ℝ} (hκ : ∀ k < rows, IsTrigSumLE (κ k) (dg k) (W k))
    {R : Fin L → ℕ → ℝ} {ρ : Fin L → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ l)
    {mass : ℕ → ℝ} (hmass : ∀ k < rows, ∑ l, |a k l| * ρ l ≤ mass k)
    {z : ℝ → ℝ} {e : ℕ} {c : ℝ} (hz : IsTrigSumLE z e c) {Δ : ℕ} (hΔ : 0 < Δ) {B : List ℚ}
    (hB : ∀ b, ∑ k ∈ (Finset.range rows).filter (fun k ↦ bandIndex Δ (dg k + e) = b),
      c * W k * mass k ≤ ((B.getD b 0 : ℚ) : ℝ)) :
    HasRowBudget n
      (fun β q ↦ z β * ∑ l, (∑ k ∈ Finset.range rows, a k l * κ k β) * R l q)
      (bandPoly Δ B) := by
  have hg : ∀ k ∈ range rows, IsTrigSumLE (fun β ↦ z β * κ k β) (dg k + e) (c * W k) :=
    fun k hk ↦ (hz.mul (hκ k (mem_range.mp hk))).mono (le_of_eq (Nat.add_comm e (dg k))) le_rfl
  have hband : ∀ b, ∑ k ∈ (range rows).filter (fun k ↦ bandIndex Δ (dg k + e) = b),
      (∑ q ∈ range n, |∑ l, a k l * R l q|) * (c * W k) ≤ ((B.getD b 0 : ℚ) : ℝ) := by
    intro b
    refine le_trans (sum_le_sum fun k hk ↦ ?_) (hB b)
    have hk' := (Finset.mem_filter.mp hk).1
    have hσ : ∑ q ∈ range n, |∑ l, a k l * R l q| ≤ mass k :=
      calc ∑ q ∈ range n, |∑ l, a k l * R l q|
          ≤ ∑ l, |a k l| * ∑ q ∈ range n, |R l q| :=
            sum_abs_sum_mul_le_sum_abs_mul_sum_abs Finset.univ (range n) (a k) R
        _ ≤ ∑ l, |a k l| * ρ l :=
            sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hR l) (abs_nonneg (a k l))
        _ ≤ mass k := hmass k (mem_range.mp hk')
    exact (mul_le_mul_of_nonneg_right hσ (hg k hk').nonneg).trans (le_of_eq (mul_comm _ _))
  refine (hasRowBudget_bandPoly_sum_mul hg (fun k q ↦ ∑ l, a k l * R l q) hΔ hband).congr
    fun q _ β ↦ ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-! ### The band list of a term as a rational program -/

/-- The band list of one term as a rational program: the entry `b < nb` is `c` times the mass
`termMass Δ rows e dg W mass b` of the term in the band `b`, the sum of `W k * mass k` over the
rows `k < rows` whose exponent `dg k + e` is in the band, over `2 ^ p`. -/
def termBands (Δ nb rows : ℕ) (c : ℚ) (e : ℕ) (dg W mass : ℕ → ℕ) (p : ℕ) : List ℚ :=
  (List.range nb).map fun b ↦ c * ((termMass Δ rows e dg W mass b : ℕ) : ℚ) / 2 ^ p

/-- The band list of a term has `nb` entries, for all arguments of the program. -/
theorem length_termBands (Δ nb rows : ℕ) (c : ℚ) (e : ℕ) (dg W mass : ℕ → ℕ) (p : ℕ) :
    (termBands Δ nb rows c e dg W mass p).length = nb := by
  rw [termBands, List.length_map, List.length_range]

/-- **The entries of the program, in rational numbers.** For `b < nb` the entry `b` of the band
list of a term is `c · N / 2 ^ p`, where `N = termMass Δ rows e dg W mass b` is the natural
number that the kernel adds up. For all arguments of the program. -/
theorem getD_termBands (Δ nb rows : ℕ) (c : ℚ) (e : ℕ) (dg W mass : ℕ → ℕ) (p : ℕ) {b : ℕ}
    (hb : b < nb) :
    (termBands Δ nb rows c e dg W mass p).getD b 0 =
      c * ((termMass Δ rows e dg W mass b : ℕ) : ℚ) / 2 ^ p := by
  unfold termBands
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb, Option.map_some,
    Option.getD_some]

/-- Past its `nb` entries the band list of a term reads `0`: for `b ≥ nb` the entry `b` with
the default `0` is `0`, for all arguments of the program. -/
theorem getD_termBands_of_le (Δ nb rows : ℕ) (c : ℚ) (e : ℕ) (dg W mass : ℕ → ℕ) (p : ℕ)
    {b : ℕ} (hb : nb ≤ b) : (termBands Δ nb rows c e dg W mass p).getD b 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none
    (le_of_eq_of_le (length_termBands Δ nb rows c e dg W mass p) hb), Option.getD_none]

/-- **What the program is.** For `b < nb` the entry `b` of the band list of a term, as a real
number, is the sum of `c · W k · (mass k / 2 ^ p)` over the rows `k < rows` with
`bandIndex Δ (dg k + e) = b`. For all natural weights, masses and degrees and all rational `c`;
past `nb` the entry is `0` (`getD_termBands_of_le`). -/
theorem cast_getD_termBands (Δ nb rows : ℕ) (c : ℚ) (e : ℕ) (dg W mass : ℕ → ℕ) (p : ℕ) {b : ℕ}
    (hb : b < nb) :
    (((termBands Δ nb rows c e dg W mass p).getD b 0 : ℚ) : ℝ) =
      ∑ k ∈ (Finset.range rows).filter (fun k ↦ bandIndex Δ (dg k + e) = b),
        (c : ℝ) * (W k : ℝ) * ((mass k : ℝ) / 2 ^ p) := by
  rw [getD_termBands Δ nb rows c e dg W mass p hb, termMass_eq_sum]
  push_cast
  rw [mul_sum, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun k _ ↦ by ring

/-- **One term with the band list of the program.** Let `κ k`, `k < rows`, be trigonometric
sums of degrees at most `dg k` with the natural bounds `W k`, and `z` a trigonometric sum of
degree at most `e` with the rational bound `c`. Let `a k l` be real data, let the rows `R l`,
`l : Fin L`, have absolute values that add up to at most `ρ l` on the slots `q < n`, and let
`mass k / 2 ^ p ≥ ∑_l |a k l| ρ l` for `k < rows`, with natural `mass k`. If `Δ > 0` and the
bands `bandIndex Δ (dg k + e)` of all `k < rows` are below `nb`, then the row of the `n`
entries `z β · ∑_l (∑_{k<rows} a k l · κ k β) · R l q` has the budget of the band list
`termBands Δ nb rows c e dg W mass p`. -/
theorem hasRowBudget_bandPoly_termBands {rows L n : ℕ} {a : ℕ → Fin L → ℝ} {κ : ℕ → ℝ → ℝ}
    {dg W : ℕ → ℕ} (hκ : ∀ k < rows, IsTrigSumLE (κ k) (dg k) (W k))
    {R : Fin L → ℕ → ℝ} {ρ : Fin L → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ l)
    {mass : ℕ → ℕ} {p : ℕ} (hmass : ∀ k < rows, ∑ l, |a k l| * ρ l ≤ (mass k : ℝ) / 2 ^ p)
    {z : ℝ → ℝ} {e : ℕ} {c : ℚ} (hz : IsTrigSumLE z e c) {Δ nb : ℕ} (hΔ : 0 < Δ)
    (hnb : ∀ k < rows, bandIndex Δ (dg k + e) < nb) :
    HasRowBudget n
      (fun β q ↦ z β * ∑ l, (∑ k ∈ Finset.range rows, a k l * κ k β) * R l q)
      (bandPoly Δ (termBands Δ nb rows c e dg W mass p)) := by
  refine hasRowBudget_bandPoly_mul_sum_sum (W := fun k ↦ (W k : ℝ))
    (mass := fun k ↦ (mass k : ℝ) / 2 ^ p) hκ hR hmass hz hΔ fun b ↦ ?_
  rcases lt_or_ge b nb with hb | hb
  · exact le_of_eq (cast_getD_termBands Δ nb rows c e dg W mass p hb).symm
  · rw [getD_termBands_of_le Δ nb rows c e dg W mass p hb, Rat.cast_zero]
    exact le_of_eq (sum_eq_zero fun k hk ↦ absurd (Finset.mem_filter.mp hk).2
      (ne_of_lt (lt_of_lt_of_le (hnb k (mem_range.mp (Finset.mem_filter.mp hk).1)) hb)))

/-! ### Lists of terms on one family of rows -/

/-- **A list of terms on one family of rows, in bands.** Let `T` be a list of terms. For every
term `τ` of `T` let `κ τ k`, `k < rows τ`, be trigonometric sums of degrees at most `dg τ k`
with the natural bounds `W τ k`, let `z τ` be a trigonometric sum of degree at most `e τ` with
the rational bound `c τ`, let `a τ k l` be real data, and let `mass τ k / 2 ^ p` be at least
`∑_l |a τ k l| ρ l` for `k < rows τ`, where the rows `R l`, `l : Fin L`, have absolute values
that add up to at most `ρ l` on the slots `q < n`. If `Δ > 0` and the bands of all exponents
`dg τ k + e τ` are below `nb`, then the row of the `n` entries
`∑_l (∑_{τ ∈ T} z τ β · ∑_{k < rows τ} a τ k l · κ τ k β) · R l q` has the budget of the sum
of the band lists `termBands` of the terms. For all lists over any index type; the general
form of `hasRowBudget_bandPoly_termBands` for more than one term. -/
theorem hasRowBudget_bandPoly_list_termBands {ι : Type*} {L n : ℕ} (T : List ι)
    {rows : ι → ℕ} {a : ι → ℕ → Fin L → ℝ} {κ : ι → ℕ → ℝ → ℝ} {dg W : ι → ℕ → ℕ}
    (hκ : ∀ τ ∈ T, ∀ k < rows τ, IsTrigSumLE (κ τ k) (dg τ k) (W τ k))
    {R : Fin L → ℕ → ℝ} {ρ : Fin L → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ l)
    {mass : ι → ℕ → ℕ} {p : ℕ}
    (hmass : ∀ τ ∈ T, ∀ k < rows τ, ∑ l, |a τ k l| * ρ l ≤ (mass τ k : ℝ) / 2 ^ p)
    {z : ι → ℝ → ℝ} {e : ι → ℕ} {c : ι → ℚ} (hz : ∀ τ ∈ T, IsTrigSumLE (z τ) (e τ) (c τ))
    {Δ nb : ℕ} (hΔ : 0 < Δ)
    (hnb : ∀ τ ∈ T, ∀ k < rows τ, bandIndex Δ (dg τ k + e τ) < nb) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (T.map fun τ ↦
        z τ β * ∑ k ∈ Finset.range (rows τ), a τ k l * κ τ k β).sum * R l q)
      (bandPoly Δ ((T.map fun τ ↦
        termBands Δ nb (rows τ) (c τ) (e τ) (dg τ) (W τ) (mass τ) p).foldr bandAdd [])) := by
  induction T with
  | nil =>
    simp only [List.map_nil, List.sum_nil, zero_mul, sum_const_zero, List.foldr_nil, bandPoly]
    exact hasRowBudget_zero n
  | cons τ T ih =>
    have h₁ := hasRowBudget_bandPoly_termBands (hκ τ List.mem_cons_self) hR
      (hmass τ List.mem_cons_self) (hz τ List.mem_cons_self) hΔ (hnb τ List.mem_cons_self)
    have h₂ := ih (fun σ hσ ↦ hκ σ (List.mem_cons_of_mem τ hσ))
      (fun σ hσ ↦ hmass σ (List.mem_cons_of_mem τ hσ))
      (fun σ hσ ↦ hz σ (List.mem_cons_of_mem τ hσ))
      (fun σ hσ ↦ hnb σ (List.mem_cons_of_mem τ hσ))
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, bandPoly_bandAdd]
    refine (h₁.add h₂).congr fun q _ β ↦ ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ by ring

/-- **The entries of the band list of a list of terms, as natural numbers.** If the rational
bound `c τ` of every term `τ` of the list `T` is the natural number `c₈ τ` over a common
denominator `D`, then for `b < nb` the entry `b` of the sum of the band lists `termBands` of
the terms is the natural number `∑_{τ ∈ T} c₈ τ · termMass … b`, written as the fold that a
kernel evaluates, over `D · 2 ^ p`. For all lists over any index type and all arguments of the
programs. -/
theorem getD_foldr_bandAdd_termBands {ι : Type*} (T : List ι) (Δ nb : ℕ) (rows : ι → ℕ)
    {c : ι → ℚ} {c₈ : ι → ℕ} {D : ℚ} (hc : ∀ τ ∈ T, c τ = (c₈ τ : ℚ) / D) (e : ι → ℕ)
    (dg W mass : ι → ℕ → ℕ) (p : ℕ) {b : ℕ} (hb : b < nb) :
    ((T.map fun τ ↦ termBands Δ nb (rows τ) (c τ) (e τ) (dg τ) (W τ) (mass τ) p).foldr
        bandAdd []).getD b 0 =
      ((T.foldr (fun τ s ↦ Nat.add (Nat.mul (c₈ τ)
        (termMass Δ (rows τ) (e τ) (dg τ) (W τ) (mass τ) b)) s) 0 : ℕ) : ℚ) /
          (D * 2 ^ p) := by
  induction T with
  | nil => simp only [List.map_nil, List.foldr_nil, List.getD_nil, Nat.cast_zero, zero_div]
  | cons τ T ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [getD_bandAdd, getD_termBands Δ nb (rows τ) (c τ) (e τ) (dg τ) (W τ) (mass τ) p hb,
      ih fun σ hσ ↦ hc σ (List.mem_cons_of_mem τ hσ), hc τ List.mem_cons_self, Nat.add_eq,
      Nat.mul_eq, Nat.cast_add, Nat.cast_mul, add_div, div_mul_eq_mul_div, div_div]

/-- **Past the last band the band list of a list of terms reads zero**: for `b ≥ nb` the entry
`b`, with the default `0`, of the sum of the band lists `termBands` of the terms of a list is
`0`. For all lists over any index type and all arguments of the programs. -/
theorem getD_foldr_bandAdd_termBands_of_le {ι : Type*} (T : List ι) (Δ nb : ℕ)
    (rows : ι → ℕ) (c : ι → ℚ) (e : ι → ℕ) (dg W mass : ι → ℕ → ℕ) (p : ℕ) {b : ℕ}
    (hb : nb ≤ b) :
    ((T.map fun τ ↦ termBands Δ nb (rows τ) (c τ) (e τ) (dg τ) (W τ) (mass τ) p).foldr
        bandAdd []).getD b 0 = 0 := by
  induction T with
  | nil => simp only [List.map_nil, List.foldr_nil, List.getD_nil]
  | cons τ T ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [getD_bandAdd, getD_termBands_of_le Δ nb (rows τ) (c τ) (e τ) (dg τ) (W τ) (mass τ) p
      hb, ih, add_zero]

end PDE.Analysis
