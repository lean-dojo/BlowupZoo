/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualLaurent
public import NavierStokes.Nonuniqueness.Exact.Transport.RowValues
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Bridge
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurentParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# How far a combination of rows, a series and a weighted integral move with their inputs

## Motivation

The certificate of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) evaluates the
series of level 8 (combinations `∑_l H_l K_l` of angular rows with first stages) at inputs that
are close to the exact ones, and pairs the resulting rows against `sin θ`. How far is a
combination at perturbed first stages and perturbed angular rows from the exact one, and how
far do the values of a series and the integral of a product of two series move, in terms of
numbers that a kernel check can read from the perturbed rows?

## The idea

Two numbers measure a coefficient row `a` on a window of `n` slots: the distance to a second
row `a'`, slot by slot (`|a i - a' i| ≤ ε` for `i < n`), and the size `∑_{i < n} |a i|`. A
combination of angular rows is bilinear in the first stages and the rows, so the difference of
two combinations is a sum of terms with one difference and one factor in each. A row within `ε`
of a row of size `S` on `n` slots has size at most `S + n ε`. A series of a row is at most the
size of the row, two series differ by at most the number of slots times the distance, and the
integral of a product of two functions against `sin θ` over `[0, π/2]` moves by at most
`δ_f (S_g + δ_g) + S_f δ_g`, because the weight is nonnegative and has integral `1`.

## Main results

All statements hold for all rows, all windows and all real bounds (scope: all).

* `abs_le_of_sum_abs_le`, `sum_abs_le_of_near`: an entry is at most the size, and the size of
  a row near a second row.
* `abs_rowCombination_sub_le`, `abs_rowCombination_sub_le_of_le`, `sum_abs_rowCombination_le`:
  combinations `∑_l H_l K_l` of angular rows, both arguments perturbed.
* `abs_add_sub_add_le`, `sum_abs_add_le`: sums of two rows.
* `abs_laurentSin_le`, `abs_laurentSin_sub_le_of_entries`, `continuous_laurentSin`,
  `abs_laurentEval_le`, `abs_laurentEval_sub_le_of_entries`, `continuous_laurentEval`: the
  values of a series against the size and the distance of its row.
* `abs_integral_mul_sin_sub_le`, `abs_integral_laurentEval_mul_sin_sub_le`: the integral of a
  product against `sin θ` over `[0, π/2]`, for functions and for series of rows.

## Relations

`rowCombination`, `laurentEval`, `continuous_laurentCos`
(`Profile/FiniteRank/Odd/RowForms.lean`); `laurentCos`, `laurentSin`, `abs_laurentSin_sub_le'`
(PDEAtlas, `TrigLaurent.lean`, `TrigLaurentParts.lean`); `abs_laurentCos_le`
(`Profile/FiniteRank/Laurent/Bridge.lean`); `abs_laurentCos_sub_le_of_entries`
(`Exact/Transport/RowSeries.lean`); `abs_mul_sub_mul_le`, `abs_le_add_of_abs_sub_le`
(`Exact/Transport/RowValues.lean`). The distance and the size of products, shifts and multiples
of rows are those of row expressions, `RowExpr.abs_coeff_sub_le` and `RowExpr.sum_abs_coeff_le`
(`Upstream/SymLean/Numerics/RowExpr.lean`). `Exact/InverseResidual/OperatorSeriesNear.lean`
applies the lemmas on combinations to the series of level 8. The lemmas on `laurentSin` and on
`laurentEval` are general and are candidates for PDEAtlas.

## What stays open

Nothing here. The distances of the first stages and of the angular rows, and the sizes of the
perturbed rows, are hypotheses: they come from the stored words and from the kernel program.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis Finset
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval continuous_laurentCos)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_mul_sub_mul_le abs_le_add_of_abs_sub_le
  abs_laurentCos_le abs_laurentCos_sub_le_of_entries)

/-! ### The two measures of a row -/

/-- An entry of a row on a window is at most a bound of the size of the row on the window. -/
theorem abs_le_of_sum_abs_le {a : ℕ → ℝ} {n i : ℕ} {S : ℝ} (hS : ∑ j ∈ range n, |a j| ≤ S)
    (hi : i < n) : |a i| ≤ S :=
  (single_le_sum (f := fun j ↦ |a j|) (fun j _ ↦ abs_nonneg (a j)) (mem_range.mpr hi)).trans hS

/-- **The size of a row near a second row**: a row within `ε` of a row of size at most `S` on a
window of `n` slots has size at most `S + n ε` on the window. -/
theorem sum_abs_le_of_near {a a' : ℕ → ℝ} {n : ℕ} {ε S : ℝ} (h : ∀ i < n, |a i - a' i| ≤ ε)
    (hS : ∑ i ∈ range n, |a' i| ≤ S) : ∑ i ∈ range n, |a i| ≤ S + (n : ℝ) * ε := by
  have h1 : ∑ i ∈ range n, |a i| ≤ ∑ i ∈ range n, (|a' i| + ε) :=
    sum_le_sum fun i hi ↦ by
      have h2 := abs_sub_abs_le_abs_sub (a i) (a' i)
      have h3 := h i (mem_range.mp hi)
      linarith
  have h4 : ∑ i ∈ range n, (|a' i| + ε) = ∑ i ∈ range n, |a' i| + (n : ℝ) * ε := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  linarith

/-! ### Combinations of angular rows -/

/-- **A combination of angular rows with both arguments perturbed**, at one slot: the
difference of `∑_l H_l K_l` and `∑_l H'_l K'_l` is at most
`∑_l (|H_l - H'_l| |K_l| + |H'_l| |K_l - K'_l|)`. -/
theorem abs_rowCombination_sub_le {L : ℕ} (H H' : Fin L → ℝ) (K K' : Fin L → ℕ → ℝ) (i : ℕ) :
    |rowCombination H K i - rowCombination H' K' i| ≤
      ∑ l, (|H l - H' l| * |K l i| + |H' l| * |K l i - K' l i|) := by
  unfold rowCombination
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ ↦ ?_)
  have e : H l * K l i - H' l * K' l i = (H l - H' l) * K l i + H' l * (K l i - K' l i) := by
    ring
  rw [e]
  exact (abs_add_le _ _).trans (le_of_eq (by rw [abs_mul, abs_mul]))

/-- **A combination of angular rows from bounds of the perturbed data**, at one slot: with
first stages within `e l`, angular rows within `η` and perturbed angular rows of absolute value
at most `κ l` at the slot, the two combinations differ by at most
`∑_l (e_l (κ_l + η) + |H'_l| η)`. -/
theorem abs_rowCombination_sub_le_of_le {L : ℕ} {H H' : Fin L → ℝ} {K K' : Fin L → ℕ → ℝ}
    {e κ : Fin L → ℝ} {η : ℝ} {i : ℕ} (hH : ∀ l, |H l - H' l| ≤ e l)
    (hK : ∀ l, |K l i - K' l i| ≤ η) (hκ : ∀ l, |K' l i| ≤ κ l) :
    |rowCombination H K i - rowCombination H' K' i| ≤ ∑ l, (e l * (κ l + η) + |H' l| * η) := by
  refine (abs_rowCombination_sub_le H H' K K' i).trans (sum_le_sum fun l _ ↦ ?_)
  have h1 : |K l i| ≤ κ l + η := abs_le_add_of_abs_sub_le (hκ l) (hK l)
  exact add_le_add (mul_le_mul (hH l) h1 (abs_nonneg _) ((abs_nonneg _).trans (hH l)))
    (mul_le_mul_of_nonneg_left (hK l) (abs_nonneg _))

/-- **The size of a combination of angular rows** on a window of `n` slots is at most
`∑_l |H_l|` times the size of the row `K_l`. -/
theorem sum_abs_rowCombination_le {L : ℕ} (H : Fin L → ℝ) (K : Fin L → ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, |rowCombination H K i| ≤ ∑ l, |H l| * ∑ i ∈ range n, |K l i| := by
  have h1 : ∀ i ∈ range n, |rowCombination H K i| ≤ ∑ l, |H l| * |K l i| := fun i _ ↦ by
    unfold rowCombination
    exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ by rw [mul_sum]

/-! ### Sums of two rows -/

/-- **A sum of two rows**, at one slot: the distances add. -/
theorem abs_add_sub_add_le {a a' b b' : ℕ → ℝ} {i : ℕ} {ε δ : ℝ} (ha : |a i - a' i| ≤ ε)
    (hb : |b i - b' i| ≤ δ) : |(a + b) i - (a' + b') i| ≤ ε + δ := by
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

/-- The size of a sum of two rows is at most the sum of the sizes. -/
theorem sum_abs_add_le (a b : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, |(a + b) i| ≤ ∑ i ∈ range n, |a i| + ∑ i ∈ range n, |b i| := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ abs_add_le (a i) (b i)

/-! ### The values of a series -/

/-- A finite sine series with fixed coefficients is continuous. -/
theorem continuous_laurentSin (T : ℕ) (φ : ℕ → ℝ) : Continuous (laurentSin T φ) := by
  unfold laurentSin
  fun_prop

/-- A sine series is at most the size of its row on its window, at every `θ`. -/
theorem abs_laurentSin_le (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    |laurentSin T φ θ| ≤ ∑ i ∈ range (2 * T + 1), |φ i| := by
  unfold laurentSin
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- **Two rows whose entries differ by at most `ε` on the window `T` have sine series within
`(2T + 1) ε`**, at every `θ`. -/
theorem abs_laurentSin_sub_le_of_entries (T : ℕ) {φ ψ : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i < 2 * T + 1, |φ i - ψ i| ≤ ε) (θ : ℝ) :
    |laurentSin T φ θ - laurentSin T ψ θ| ≤ ((2 * T + 1 : ℕ) : ℝ) * ε := by
  refine (abs_laurentSin_sub_le' T φ ψ θ).trans ?_
  calc ∑ i ∈ range (2 * T + 1), |φ i - ψ i| ≤ ∑ _i ∈ range (2 * T + 1), ε :=
        sum_le_sum fun i hi ↦ h i (mem_range.mp hi)
    _ = ((2 * T + 1 : ℕ) : ℝ) * ε := by rw [sum_const, card_range, nsmul_eq_mul]

/-- A series of either kind (`laurentEval`: cosine or sine) is continuous. -/
theorem continuous_laurentEval (isCos : Bool) (T : ℕ) (φ : ℕ → ℝ) :
    Continuous (laurentEval isCos T φ) := by
  cases isCos
  · exact continuous_laurentSin T φ
  · exact continuous_laurentCos T φ

/-- **A series of either kind is at most the size of its row** on its window, at every `θ`. -/
theorem abs_laurentEval_le (isCos : Bool) (T : ℕ) (φ : ℕ → ℝ) (θ : ℝ) :
    |laurentEval isCos T φ θ| ≤ ∑ i ∈ range (2 * T + 1), |φ i| := by
  cases isCos
  · exact abs_laurentSin_le T φ θ
  · exact abs_laurentCos_le T φ θ

/-- **Two rows within `ε` on the window `T` have series of either kind within `(2T + 1) ε`**,
at every `θ`. -/
theorem abs_laurentEval_sub_le_of_entries (isCos : Bool) (T : ℕ) {φ ψ : ℕ → ℝ} {ε : ℝ}
    (h : ∀ i < 2 * T + 1, |φ i - ψ i| ≤ ε) (θ : ℝ) :
    |laurentEval isCos T φ θ - laurentEval isCos T ψ θ| ≤ ((2 * T + 1 : ℕ) : ℝ) * ε := by
  cases isCos
  · exact abs_laurentSin_sub_le_of_entries T h θ
  · exact abs_laurentCos_sub_le_of_entries T h θ

/-! ### The integral of a product against `sin θ` -/

/-- **The integral of a product against `sin θ` over `[0, π/2]`.** For continuous functions
with `|f - f'| ≤ δf`, `|g - g'| ≤ δg`, `|f'| ≤ Sf` and `|g'| ≤ Sg` on `[0, π/2]`, the
integrals of `f g sin θ` and of `f' g' sin θ` differ by at most `δf (Sg + δg) + Sf δg`: the
weight `sin θ` is nonnegative and has integral `1`. -/
theorem abs_integral_mul_sin_sub_le {f f' g g' : ℝ → ℝ} {δf δg Sf Sg : ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hg : Continuous g) (hg' : Continuous g')
    (hdf : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f θ - f' θ| ≤ δf)
    (hdg : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |g θ - g' θ| ≤ δg)
    (hSf : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |f' θ| ≤ Sf)
    (hSg : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), |g' θ| ≤ Sg) :
    |(∫ θ in (0 : ℝ)..Real.pi / 2, f θ * g θ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..Real.pi / 2, f' θ * g' θ * Real.sin θ| ≤
      δf * (Sg + δg) + Sf * δg := by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have c1 : Continuous fun θ ↦ f θ * g θ * Real.sin θ := (hf.mul hg).mul Real.continuous_sin
  have c2 : Continuous fun θ ↦ f' θ * g' θ * Real.sin θ :=
    (hf'.mul hg').mul Real.continuous_sin
  have i1 : IntervalIntegrable (fun θ ↦ f θ * g θ * Real.sin θ) MeasureTheory.volume 0
      (Real.pi / 2) := c1.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ ↦ f' θ * g' θ * Real.sin θ) MeasureTheory.volume 0
      (Real.pi / 2) := c2.intervalIntegrable _ _
  have i3 : IntervalIntegrable
      (fun θ ↦ |f θ * g θ * Real.sin θ - f' θ * g' θ * Real.sin θ|) MeasureTheory.volume 0
      (Real.pi / 2) := (c1.sub c2).abs.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ ↦ (δf * (Sg + δg) + Sf * δg) * Real.sin θ)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have hC : ∫ θ in (0 : ℝ)..Real.pi / 2, (δf * (Sg + δg) + Sf * δg) * Real.sin θ =
      δf * (Sg + δg) + Sf * δg := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi_div_two,
      sub_zero, mul_one]
  rw [← intervalIntegral.integral_sub i1 i2]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans
    ((intervalIntegral.integral_mono_on hle i3 i4 fun θ hθ ↦ ?_).trans_eq hC)
  have hs : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hmul := abs_mul_sub_mul_le (hdf θ hθ) (hdg θ hθ) (hSf θ hθ)
    (abs_le_add_of_abs_sub_le (hSg θ hθ) (hdg θ hθ))
  rw [← sub_mul, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_right hmul hs

/-- **The integral of a product of two series against `sin θ` over `[0, π/2]`**, from the
distances and the sizes of the rows. For rows `a`, `b` within `εa`, `εb` of rows `a'`, `b'` of
sizes at most `A`, `B` on the windows `T`, `S`, and series of either kind, the two integrals
differ by at most `(2T + 1) εa (B + (2S + 1) εb) + A (2S + 1) εb`. -/
theorem abs_integral_laurentEval_mul_sin_sub_le (ca cb : Bool) {T S : ℕ} {a a' b b' : ℕ → ℝ}
    {εa εb A B : ℝ} (ha : ∀ i < 2 * T + 1, |a i - a' i| ≤ εa)
    (hb : ∀ j < 2 * S + 1, |b j - b' j| ≤ εb) (hA : ∑ i ∈ range (2 * T + 1), |a' i| ≤ A)
    (hB : ∑ j ∈ range (2 * S + 1), |b' j| ≤ B) :
    |(∫ θ in (0 : ℝ)..Real.pi / 2,
          laurentEval ca T a θ * laurentEval cb S b θ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          laurentEval ca T a' θ * laurentEval cb S b' θ * Real.sin θ| ≤
      ((2 * T + 1 : ℕ) : ℝ) * εa * (B + ((2 * S + 1 : ℕ) : ℝ) * εb) +
        A * (((2 * S + 1 : ℕ) : ℝ) * εb) :=
  abs_integral_mul_sin_sub_le (continuous_laurentEval ca T a) (continuous_laurentEval ca T a')
    (continuous_laurentEval cb S b) (continuous_laurentEval cb S b')
    (fun θ _ ↦ abs_laurentEval_sub_le_of_entries ca T ha θ)
    (fun θ _ ↦ abs_laurentEval_sub_le_of_entries cb S hb θ)
    (fun θ _ ↦ (abs_laurentEval_le ca T a' θ).trans hA)
    (fun θ _ ↦ (abs_laurentEval_le cb S b' θ).trans hB)

end NavierStokes.Nonuniqueness.Exact.InverseResidual
