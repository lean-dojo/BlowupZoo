/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.Columns
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnNode
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.BallEnclosures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `BallEnclosures` from the integrals of the fields that the node kernel pairs

## Motivation

`OddMatrix.BallEnclosures r₁₂ r_Ω` asks for the integrals over the ball `Ω` of radius `32` of
`⟨q_i, E_j⟩` and `⟨E_i, E_j⟩`, for the raw residual columns `E_j` of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) at the stored eigenvalue, within `r₁₂` and `r_Ω` of the
stored centres. The node kernel of the ball family works with the stored eigenfunction in the
place of the normalized one and with the multipliers as integers over `2^61`: the fields of
its entries are `blockField columnTableField g k`, the columns `X_k = T'_k + Q ψ̄_k` and the
fields `Q ψ̄_i`. Which enclosures of the integrals of these fields give `BallEnclosures`, and
are the integers of the programs the stored multipliers?

## The idea

By `Exact/OddBall/Columns.lean` the integrals of the columns `E_j` differ from those of the
fields `X_j` by terms with the factor `‖v_raw‖⁻¹ - 1`, which are bounded through
`|‖v_raw‖⁻¹ - 1| ≤ ρ` and bounds `a_i`, `x_j` of the norms on the ball of `Q ψ̄_i`, `X_j`. So
if `∫_Ω ⟨Q ψ̄_i, X_j⟩` is within `e^A_ij` of a number `c^A_ij` and `∫_Ω ⟨X_i, X_j⟩` within
`e^X_ij` of a number `c^X_ij`, then by the triangle inequality, for every number `C`,

* `|∫_Ω ⟨q_i, E_j⟩ - C| ≤ |ν_i⁻¹| (e^A_ij + 2 |μ_j| ρ a_i) + |ν_i⁻¹ c^A_ij - C|`,
* `|∫_Ω ⟨E_i, E_j⟩ - C| ≤ e^X_ij + 2 ρ (|μ_j| x_i + |μ_i| x_j) + 4 ρ² |μ_i| |μ_j| + |c^X_ij - C|`,

and `BallEnclosures` holds when the right sides at the stored centres are at most `r₁₂` and
`r_Ω`. The pairing is symmetric, and so is the stored centre of `GR`, by a kernel check of its
625 integers. So the integrals of `⟨X_i, X_j⟩` and the condition on `r_Ω` are needed for
`i ≤ j` only, the pairs that the node kernel has.

A retained eigenfunction `ψ̄_j` is a class in `L²(Ω)`, and the node kernel works with its
smooth function. The two agree almost everywhere on the ball, so the fields of the entries of
a block have the integrals over the ball of the columns `X_j` and of the fields `Q ψ̄_i`: the
entry `j < 25` of every block is `X_j`, and the entry `25 + i mod 5` of the block `⌊i / 5⌋` is
`Q ψ̄_i`.

The multiplier `μ_j` is the exact dyadic value of a stored binary64 word. The kernel decodes
the 25 words, compares them with the integers `multiplierNumerator j` over `2^61`, and bounds
the integers by `21 · 2^61`.

## Main results

All for one example, the November data.

* `binary64DyadicValue_multiplier_eq`, `multiplier_eq_multiplierNumerator_div` (the 25 stored
  multipliers; one kernel check): `μ_j = multiplierNumerator j / 2^61`. The bound `|μ_j| ≤ 21`
  is `OddMatrix.abs_multiplier_le` (`ExactCert/OddMatrix/BallEnclosures.lean`).
* `inner_frame_columnTableField_point_eq_mul_sub` (all nodes `u > 0`, `v > 0`, all
  `0 < θ < π`): the frame components of `columnTableField` on the meridian of a node through
  the two tables and the integer multiplier of `columnTable_sound`, the form in which a node
  theorem takes the table parts of its fields.
* `blockField_ae_eq_ballColumn`, `blockField_add_mod_ae_eq` (all blocks; the second for all table
  fields): the fields of the entries of a block on the ball.
* `setIntegral_inner_blockField_blockField`, `setIntegral_inner_blockField_blockField_add`,
  `setIntegral_inner_self_blockField`, `setIntegral_inner_self_blockField_add`: the four
  families of integrals over the ball of the fields of the entries.
* `centerR_symm` (the 625 stored integers; a kernel check): the centre of `GR` is symmetric.
* `ballEnclosures_of_column_enclosures`, `ballEnclosures_of_blockField_enclosures` (all
  `ρ ≤ 1/2`, all centres, errors, bounds of the diagonal integrals and radii):
  `BallEnclosures r₁₂ r_Ω` from enclosures of the integrals of the fields `X_j` and `Q ψ̄_i`;
  the second with the integrals written with `blockField columnTableField`.

## Relations

`OddMatrix.BallEnclosures` and `residual_le_of_ballEnclosures`
(`ExactCert/OddMatrix/BallEnclosures.lean`), which turns the conclusion into (4.78);
`abs_setIntegral_inner_qOdd_rawResidualOddAt_sub_le`,
`abs_setIntegral_inner_rawResidualOddAt_sub_le`, `inner_frame_columnTableField_point`,
`eval_columnTableTrig` (`Exact/OddBall/Columns.lean`); `blockField`, `blockField_of_lt`,
`blockField_add` (`ExactCert/OddBall/ColumnNode.lean`); `multiplierNumerator`
(`ExactCert/OddBall/Programs.lean`); `November.psiOdd_ae`
(`Exact/Forcing/NovemberFieldRows.lean`). `columnTable_sound`
(`Exact/OddBall/ColumnTableSound.lean`) states the table rows of a column at a node for the
two tables and the integer of `inner_frame_columnTableField_point_eq_mul_sub`, and
`blockOut_cs` (`ColumnNode.lean`) pairs the fields `blockField T g k` at a node for table
parts `T` with such frame components; the node theorem `ballBlockOut_cs`
(`ExactCert/OddBall/NodeEnclosure.lean`) has the identity of
`inner_frame_columnTableField_point_eq_mul_sub` as its hypothesis on the table parts.
`upperQ_symm` (`ExactCert/OddMatrix/Tests.lean`) is the kernel check of `centerR_symm` for the
upper matrix of `GQ`. The eigenvalues `ν_i` as numbers are
`November.oddEigenTable_eigenvalue_eq` and `oddEigenTable_eigenvalue_ge`
(`ExactCert/Forcing/OddValues.lean`), and a bound of `ρ` is
`OddFields.abs_inv_rawNorm_sub_one_le` (`ExactCert/OddFields/CrossFinal.lean`).

## What stays open

The enclosures of the integrals of the fields of the blocks are hypotheses: they are the rule
over the nodes of the ball family. No radius is computed here, and the bound `ρ` is a
hypothesis.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open MeasureTheory PDE.CoordinateSystems.Spherical
open PDE.Analysis (TrigPoly2)
open CAS.Numerics (binary64DyadicValue)
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.OddMatrix (BallEnclosures centerBR centerR)
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd multiplier rawEigenfunction
  rawEigenvalue rawNorm profile Q psiOdd oddEigenTable rawResidualOddAt psiOdd_ae)
open scoped RealInnerProductSpace

/-! ### The multipliers as numbers -/

/-- **The 25 stored multipliers are the integers of the programs over `2^61`**: the exact
dyadic value of the binary64 word of `μ_j` is `multiplierNumerator j / 2^61`, for every
`j < 25`. The kernel decodes the 25 words and compares rational numbers. -/
theorem binary64DyadicValue_multiplier_eq : ∀ j : Fin 25,
    binary64DyadicValue (Data.InverseOdd.multiplier j) =
      (multiplierNumerator j : ℚ) / 2 ^ 61 := by
  cega

/-- **`μ_j = multiplierNumerator j / 2^61`** as real numbers, for every `j < 25`: the stored
multiplier is the real cast of the dyadic value of its word. -/
theorem multiplier_eq_multiplierNumerator_div (j : Fin 25) :
    multiplier j = (multiplierNumerator j : ℝ) / 2 ^ 61 := by
  have h : multiplier j =
      ((binary64DyadicValue (Data.InverseOdd.multiplier j) : ℚ) : ℝ) := rfl
  rw [h, binary64DyadicValue_multiplier_eq j, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
    Rat.cast_ofNat]

/-! ### The table of a column at a node, in the numbers of the programs -/

/-- **The frame components of `T'_c` at a node of the ball rule, in the numbers of the
programs.** At the node `r = 32 u / v` with `u > 0`, `v > 0`, at `β = ballBeta u v` and
`0 < θ < π`, component `k` of `columnTableField c` at the meridian point of radius `r` and
polar angle `θ` is `cos² β / sin β` times `p_k (β, θ) - (m / 2^61) q_k (β, θ)`, with the
residual table `p_k` of `Φ_c` at the stored eigenvalue, the weighted velocity table `q_k` of
the stored eigenfunction and `m = multiplierNumerator c`. The right side has the two tables
and the integer multiplier of `columnTable_sound`
(`Exact/OddBall/ColumnTableSound.lean`); a node theorem for arbitrary table parts takes the
frame components of the table part in this form. -/
theorem inner_frame_columnTableField_point_eq_mul_sub {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (c : Fin 25) (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ⟪frame θ 0 k, columnTableField c (point (32 * u / v) θ 0)⟫ =
      Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) *
        (((rawInverseOdd c).rawResidualTrig profile rawEigenvalue k :
            TrigPoly2 2007 1001 ℝ).eval (ballBeta u v) θ -
          (multiplierNumerator c : ℝ) / 2 ^ 61 *
            (rawEigenfunction.weightedVelocityTrig k).eval (ballBeta u v) θ) := by
  rw [inner_frame_columnTableField_point hu hv c k hθ, eval_columnTableTrig,
    multiplier_eq_multiplierNumerator_div]

/-! ### The fields of the entries of a block -/

/-- **On the ball the field of the entry `j < 25` of a block is the column `X_j`**, almost
everywhere, for every block `g`: `blockField columnTableField g j` is `T'_j + Q ψ̄_j` with the
smooth function of the retained eigenfunction, which agrees with `ψ̄_j` almost everywhere on
the ball of radius `32`. -/
theorem blockField_ae_eq_ballColumn (g : ℕ) (j : Fin 25) :
    blockField columnTableField g j =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)]
      ballColumn j := by
  filter_upwards [psiOdd_ae j] with y hy
  rw [blockField_of_lt columnTableField g j.isLt y, Fin.eta, ballColumn, hy]
  exact add_comm _ _

/-- **On the ball the field of the entry `25 + i mod 5` of the block `⌊i / 5⌋` is `Q ψ̄_i`**,
almost everywhere, for every family `T` of table fields and every retained odd eigenfunction
`i`: the entries from `25` on have no table, and `5 ⌊i / 5⌋ + i mod 5 = i`. -/
theorem blockField_add_mod_ae_eq (T : Fin 25 → ℝ^3 → ℝ^3) (i : Fin 25) :
    blockField T ((i : ℕ) / 5) (25 + (i : ℕ) % 5) =ᵐ[volume.restrict (Metric.ball (0 : ℝ^3) 32)]
      fun y ↦ Q y (psiOdd i y) := by
  have h : 5 * ((i : ℕ) / 5) + (i : ℕ) % 5 < 25 := by
    have hi := i.isLt
    omega
  have e : (⟨5 * ((i : ℕ) / 5) + (i : ℕ) % 5, h⟩ : Fin 25) = i :=
    Fin.ext (Nat.div_add_mod (i : ℕ) 5)
  filter_upwards [psiOdd_ae i] with y hy
  rw [blockField_add T h y, e, hy]

/-- **The pairing over the ball of two columns is the pairing of their entries in a block**:
`∫_Ω ⟨blockField g i, blockField g j⟩ = ∫_Ω ⟨X_i, X_j⟩` for the fields of the entries `i`,
`j < 25` of every block `g`, with the table fields `columnTableField`. -/
theorem setIntegral_inner_blockField_blockField (g : ℕ) (i j : Fin 25) :
    ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField columnTableField g i y, blockField columnTableField g j y⟫ =
      ∫ y in Metric.ball (0 : ℝ^3) 32, ⟪ballColumn i y, ballColumn j y⟫ := by
  refine integral_congr_ae ?_
  filter_upwards [blockField_ae_eq_ballColumn g i, blockField_ae_eq_ballColumn g j] with y hi hj
  rw [hi, hj]

/-- **The pairing over the ball of a field `Q ψ̄_i` with a column is the pairing of their
entries in the block of `i`**: for `g = ⌊i / 5⌋` and the table fields `columnTableField`, the
integral `∫_Ω ⟨blockField g j, blockField g (25 + i mod 5)⟩` is `∫_Ω ⟨Q ψ̄_i, X_j⟩`. The left
side has the entries in the order of the pairs of the node kernel, the column first. -/
theorem setIntegral_inner_blockField_blockField_add (i j : Fin 25) :
    ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField columnTableField ((i : ℕ) / 5) j y,
          blockField columnTableField ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y⟫ =
      ∫ y in Metric.ball (0 : ℝ^3) 32, ⟪Q y (psiOdd i y), ballColumn j y⟫ := by
  refine integral_congr_ae ?_
  filter_upwards [blockField_ae_eq_ballColumn ((i : ℕ) / 5) j,
    blockField_add_mod_ae_eq columnTableField i] with y hj hi
  rw [hj, hi]
  exact real_inner_comm _ _

/-- **The diagonal pairing over the ball of the entry of a column** is the integral of
`|X_j|²`: `∫_Ω ⟨blockField g j, blockField g j⟩ = ∫_Ω |X_j|²`, for every block `g`. -/
theorem setIntegral_inner_self_blockField (g : ℕ) (j : Fin 25) :
    ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField columnTableField g j y, blockField columnTableField g j y⟫ =
      ∫ y in Metric.ball (0 : ℝ^3) 32, ‖ballColumn j y‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [blockField_ae_eq_ballColumn g j] with y hj
  rw [hj, real_inner_self_eq_norm_sq]

/-- **The diagonal pairing over the ball of the entry of a field `Q ψ̄_i`** is the integral of
`|Q ψ̄_i|²`, for the entry `25 + i mod 5` of the block `⌊i / 5⌋` and every family `T` of table
fields. -/
theorem setIntegral_inner_self_blockField_add (T : Fin 25 → ℝ^3 → ℝ^3) (i : Fin 25) :
    ∫ y in Metric.ball (0 : ℝ^3) 32,
        ⟪blockField T ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y,
          blockField T ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y⟫ =
      ∫ y in Metric.ball (0 : ℝ^3) 32, ‖Q y (psiOdd i y)‖ ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [blockField_add_mod_ae_eq T i] with y hi
  rw [hi, real_inner_self_eq_norm_sq]

/-! ### The reduction -/

set_option maxRecDepth 1000000 in
-- 625 comparisons of integer literals
/-- **The stored centre of `GR` is symmetric**: `centerR i j = centerR j i` for the 625 pairs
of indices, a comparison of integers by the kernel. -/
theorem centerR_symm : ∀ i j : Fin 25, centerR i j = centerR j i := by
  cega

/-- The triangle inequality through two numbers: `|G - C| ≤ e + b + |c - C|` if `|G - X| ≤ b`
and `|X - c| ≤ e`. -/
private theorem abs_sub_le_add_add {G X c C b e : ℝ} (h1 : |G - X| ≤ b) (h2 : |X - c| ≤ e) :
    |G - C| ≤ e + b + |c - C| := by
  have h3 := abs_sub_le G X C
  have h4 := abs_sub_le X c C
  linarith

/-- The triangle inequality through two numbers with a factor `n`:
`|G - C| ≤ |n| (e + b) + |n c - C|` if `|G - n J| ≤ |n| b` and `|J - c| ≤ e`. -/
private theorem abs_sub_le_mul_add_add {G n J c C b e : ℝ} (h1 : |G - n * J| ≤ |n| * b)
    (h2 : |J - c| ≤ e) : |G - C| ≤ |n| * (e + b) + |n * c - C| := by
  have h3 : |n * J - n * c| ≤ |n| * e := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg n)
  have h4 := abs_sub_le G (n * J) C
  have h5 := abs_sub_le (n * J) (n * c) C
  rw [mul_add]
  linarith

/-- **`BallEnclosures` from enclosures of the integrals of the columns with the stored
eigenfunction.** Let `‖v_raw‖⁻¹` be within `ρ ≤ 1/2` of `1`. On the ball `Ω` of radius `32`
let `∫_Ω |Q ψ̄_i|² ≤ a_i²` and `∫_Ω |X_j|² ≤ x_j²` with `a_i, x_j ≥ 0`, let `∫_Ω ⟨Q ψ̄_i, X_j⟩` be
within `eA i j` of `cA i j` for all `i`, `j`, and `∫_Ω ⟨X_i, X_j⟩` within `eX i j` of `cX i j`
for `i ≤ j`. Then `BallEnclosures r₁₂ rΩ` holds for all radii with

* `|ν_i⁻¹| (eA i j + 2 |μ_j| ρ a_i) + |ν_i⁻¹ cA i j - centerBR i j / 2^30| ≤ r₁₂` for all
  `i`, `j`;
* `eX i j + (2 ρ (|μ_j| x_i + |μ_i| x_j) + 4 ρ² |μ_i| |μ_j|) + |cX i j - c| ≤ rΩ` for
  `i ≤ j`, with the centre `c = centerR i j / 2^30`.

The pairing of two columns and the stored centre of `GR` are symmetric (`centerR_symm`), so
the entry `(j, i)` with `i ≤ j` is the entry `(i, j)`. The steps are the two enclosures of
`Exact/OddBall/Columns.lean` and the triangle inequality. -/
theorem ballEnclosures_of_column_enclosures {ρ r₁₂ rΩ : ℝ} {a x : Fin 25 → ℝ}
    {cA eA cX eX : Fin 25 → Fin 25 → ℝ} (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ j, 0 ≤ x j)
    (hAA : ∀ i : Fin 25, ∫ y in Metric.ball (0 : ℝ^3) 32, ‖Q y (psiOdd i y)‖ ^ 2 ≤ a i ^ 2)
    (hXX : ∀ j : Fin 25, ∫ y in Metric.ball (0 : ℝ^3) 32, ‖ballColumn j y‖ ^ 2 ≤ x j ^ 2)
    (hA : ∀ i j : Fin 25,
      |(∫ y in Metric.ball (0 : ℝ^3) 32, ⟪Q y (psiOdd i y), ballColumn j y⟫) - cA i j| ≤
        eA i j)
    (hX : ∀ i j : Fin 25, i ≤ j →
      |(∫ y in Metric.ball (0 : ℝ^3) 32, ⟪ballColumn i y, ballColumn j y⟫) - cX i j| ≤
        eX i j)
    (h₁₂ : ∀ i j : Fin 25,
      |(oddEigenTable.eigenvalue i)⁻¹| * (eA i j + 2 * |multiplier j| * ρ * a i) +
        |(oddEigenTable.eigenvalue i)⁻¹ * cA i j - (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂)
    (hΩ : ∀ i j : Fin 25, i ≤ j →
      eX i j + (2 * ρ * (|multiplier j| * x i + |multiplier i| * x j) +
          4 * ρ ^ 2 * |multiplier i| * |multiplier j|) +
        |cX i j - (centerR i j : ℝ) / 2 ^ 30| ≤ rΩ) :
    BallEnclosures r₁₂ rΩ := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (abs_sub_le_mul_add_add (C := (centerBR i j : ℝ) / 2 ^ 30)
      (abs_setIntegral_inner_qOdd_rawResidualOddAt_sub_le hρ hρ2 i j (ha i) (hAA i))
      (hA i j)).trans (h₁₂ i j)
  · rcases le_total i j with hij | hij
    · exact (abs_sub_le_add_add (C := (centerR i j : ℝ) / 2 ^ 30)
        (abs_setIntegral_inner_rawResidualOddAt_sub_le hρ hρ2 i j (hx i) (hx j) (hXX i)
          (hXX j)) (hX i j hij)).trans (hΩ i j hij)
    · have hs : (∫ y in Metric.ball (0 : ℝ^3) 32,
            ⟪rawResidualOddAt rawEigenvalue i y, rawResidualOddAt rawEigenvalue j y⟫) =
          ∫ y in Metric.ball (0 : ℝ^3) 32,
            ⟪rawResidualOddAt rawEigenvalue j y, rawResidualOddAt rawEigenvalue i y⟫ :=
        integral_congr_ae (Filter.Eventually.of_forall fun y ↦ real_inner_comm _ _)
      rw [hs, centerR_symm i j]
      exact (abs_sub_le_add_add (C := (centerR j i : ℝ) / 2 ^ 30)
        (abs_setIntegral_inner_rawResidualOddAt_sub_le hρ hρ2 j i (hx j) (hx i) (hXX j)
          (hXX i)) (hX j i hij)).trans (hΩ j i hij)

/-- **`BallEnclosures` from enclosures of the integrals of the fields of the blocks.** It is
`ballEnclosures_of_column_enclosures` with the four families of integrals written with the
fields `blockField columnTableField g k` of the entries of the node kernel, in the order of
its pairs: the column `j` with the entry `25 + i mod 5` of the block `⌊i / 5⌋` for
`∫_Ω ⟨Q ψ̄_i, X_j⟩`, the columns `i ≤ j` of a block `g₀` for `∫_Ω ⟨X_i, X_j⟩`, and the diagonal
pairs of these entries for `∫_Ω |Q ψ̄_i|²` and `∫_Ω |X_j|²`. The block `g₀` is arbitrary: the
columns are entries of every block. -/
theorem ballEnclosures_of_blockField_enclosures {ρ r₁₂ rΩ : ℝ} {a x : Fin 25 → ℝ}
    {cA eA cX eX : Fin 25 → Fin 25 → ℝ} (g₀ : ℕ) (hρ : |rawNorm⁻¹ - 1| ≤ ρ) (hρ2 : ρ ≤ 1 / 2)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ j, 0 ≤ x j)
    (hAA : ∀ i : Fin 25, ∫ y in Metric.ball (0 : ℝ^3) 32,
      ⟪blockField columnTableField ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y,
        blockField columnTableField ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y⟫ ≤ a i ^ 2)
    (hXX : ∀ j : Fin 25, ∫ y in Metric.ball (0 : ℝ^3) 32,
      ⟪blockField columnTableField g₀ j y, blockField columnTableField g₀ j y⟫ ≤ x j ^ 2)
    (hA : ∀ i j : Fin 25,
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField ((i : ℕ) / 5) j y,
            blockField columnTableField ((i : ℕ) / 5) (25 + (i : ℕ) % 5) y⟫) - cA i j| ≤
        eA i j)
    (hX : ∀ i j : Fin 25, i ≤ j →
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g₀ i y, blockField columnTableField g₀ j y⟫) -
        cX i j| ≤ eX i j)
    (h₁₂ : ∀ i j : Fin 25,
      |(oddEigenTable.eigenvalue i)⁻¹| * (eA i j + 2 * |multiplier j| * ρ * a i) +
        |(oddEigenTable.eigenvalue i)⁻¹ * cA i j - (centerBR i j : ℝ) / 2 ^ 30| ≤ r₁₂)
    (hΩ : ∀ i j : Fin 25, i ≤ j →
      eX i j + (2 * ρ * (|multiplier j| * x i + |multiplier i| * x j) +
          4 * ρ ^ 2 * |multiplier i| * |multiplier j|) +
        |cX i j - (centerR i j : ℝ) / 2 ^ 30| ≤ rΩ) :
    BallEnclosures r₁₂ rΩ := by
  refine ballEnclosures_of_column_enclosures hρ hρ2 ha hx (fun i ↦ ?_) (fun j ↦ ?_)
    (fun i j ↦ ?_) (fun i j hij ↦ ?_) h₁₂ hΩ
  · rw [← setIntegral_inner_self_blockField_add columnTableField i]
    exact hAA i
  · rw [← setIntegral_inner_self_blockField g₀ j]
    exact hXX j
  · rw [← setIntegral_inner_blockField_blockField_add i j]
    exact hA i j
  · rw [← setIntegral_inner_blockField_blockField g₀ i j]
    exact hX i j hij

end NavierStokes.Nonuniqueness.Exact.OddBall
