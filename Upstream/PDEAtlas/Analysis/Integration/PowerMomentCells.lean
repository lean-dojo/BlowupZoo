module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Exact polynomial masses on adjacent cells

## Motivation
How should a signed integral remainder be bounded when each cell has a different height?

## The idea
Split at consecutive knots, take absolute values, then integrate the nonnegative kernel
exactly on each subinterval. Shortening a uniform prefix moves its pieces by at most one cell.

## Main results
* `abs_moment_le_cell_sum` (all): each height multiplies the mass of its own cell.
* `partial_prefix_subcell` (all): the two adjoining full cells cover a shortened piece.
* `slope_sub_secant_eq_firstMoment` (all): a curvature moment gives the endpoint slope error.
* `abs_firstMoment_le` (all): the first moment of a bounded field costs half the squared length.
* `firstMoment_mem_clipped_cell_sums` (all): signed ranges enclose the first moment of a prefix.

## Relations
Uses `intervalIntegral.sum_integral_adjacent_intervals` and `integral_pow`; the binary
comparison in `normalized_cubic_cell_charge` uses `moment_subinterval_mass`.

## What stays open
The hypotheses on the field and its cell heights must come from the application.
-/

@[expose] public section

open MeasureTheory Set Finset

namespace PDE.Analysis

/-- Integrating a power of the distance from an endpoint gives the difference of two endpoint
powers. -/
theorem moment_subinterval_mass (n : ℕ) (top low high : ℝ) :
    ∫ t in low..high, (top - t) ^ n =
      ((top - low) ^ (n + 1) - (top - high) ^ (n + 1)) / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ n) top, integral_pow]

/-- A uniformly divided truncated prefix meets only the indicated two adjacent full cells. -/
theorem partial_prefix_subcell {i j : ℕ} (hj : j < i) {h x : ℝ} (hh : 0 ≤ h)
    (hx : ((i : ℝ) - 1) * h ≤ x) (hX : x ≤ i * h) :
    Icc ((j : ℝ) * x / i) (((j : ℝ) + 1) * x / i) ⊆
      Icc (((j : ℝ) - 1) * h) (((j : ℝ) + 1) * h) := by
  have hi : 0 < (i : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hj)
  have hji : (j : ℝ) ≤ i := by exact_mod_cast hj.le
  intro t ht
  refine ⟨le_trans ((le_div_iff₀ hi).2 ?_) ht.1, le_trans ht.2 ((div_le_iff₀ hi).2 ?_)⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_right hji hh]
  · nlinarith only [mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (j : ℝ) + 1)]

/-- The absolute moment is at most the sum of the cell heights times their exact masses, without
a global supremum. -/
theorem abs_moment_le_cell_sum {field : ℝ → ℝ} (n cells : ℕ) (knots cap : ℕ → ℝ)
    (mono : Monotone knots) (hc : ContinuousOn field (Icc (knots 0) (knots cells)))
    (hb : ∀ j < cells, ∀ t ∈ Icc (knots j) (knots (j + 1)), |field t| ≤ cap j) :
    |∫ t in knots 0..knots cells, (knots cells - t) ^ n * field t| ≤
      ∑ j ∈ range cells, cap j * (((knots cells - knots j) ^ (n + 1) -
        (knots cells - knots (j + 1)) ^ (n + 1)) / (n + 1 : ℝ)) := by
  let kernel : ℝ → ℝ := fun t ↦ (knots cells - t) ^ n
  have hk : Continuous kernel := by dsimp [kernel]; fun_prop
  have hseg {j : ℕ} (hj : j < cells) : Icc (knots j) (knots (j + 1)) ⊆
      Icc (knots 0) (knots cells) := Icc_subset_Icc (mono (Nat.zero_le _)) (mono hj)
  have hint {j : ℕ} (hj : j < cells) : IntervalIntegrable (fun t ↦ kernel t * field t)
      volume (knots j) (knots (j + 1)) :=
    (hk.continuousOn.mul (hc.mono (hseg hj))).intervalIntegrable_of_Icc (mono (Nat.le_succ j))
  change |∫ t in knots 0..knots cells, kernel t * field t| ≤ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := knots) (n := cells)
    (fun j hj ↦ hint hj)]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj' := mem_range.mp hj
  have step := mono (Nat.le_succ j)
  refine (intervalIntegral.abs_integral_le_integral_abs step).trans ?_
  rw [← moment_subinterval_mass n, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on step (hint hj').abs
    ((hk.const_mul (cap j)).intervalIntegrable ..) (fun t ht ↦ by
      have hn : 0 ≤ kernel t := pow_nonneg (sub_nonneg.mpr ((hseg hj' ht).2)) _
      rw [abs_mul, abs_of_nonneg hn, mul_comm (cap j)]
      exact mul_le_mul_of_nonneg_left (hb j hj' t ht) hn)

/-- The endpoint slope minus the secant slope is the normalized first moment of the
curvature. Apply the fundamental theorem to the affine distance times the slope minus the field. -/
theorem slope_sub_secant_eq_firstMoment {left right : ℝ} (order : left < right)
    {field slope curve : ℝ → ℝ} (hf : ContinuousOn field (Icc left right))
    (hs : ContinuousOn slope (Icc left right))
    (df : ∀ t ∈ Ioo left right, HasDerivAt field (slope t) t)
    (ds : ∀ t ∈ Ioo left right, HasDerivAt slope (curve t) t)
    (hint : IntervalIntegrable (fun t ↦ (t - left) * curve t) volume left right) :
    slope right - (field right - field left) / (right - left) =
      (∫ t in left..right, (t - left) * curve t) / (right - left) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le order.le
    (((continuousOn_id.sub continuousOn_const).mul hs).sub hf) (f' := fun t ↦ (t - left) * curve t)
    (fun t ht ↦ by
      convert ((((hasDerivAt_id t).sub_const left).mul (ds t ht)).sub (df t ht)) using 1
      simp) hint
  rw [h]
  dsimp
  field_simp [ne_of_gt (sub_pos.mpr order)]
  ring

/-- A uniformly bounded integrand costs half the squared length in its first moment from zero. -/
theorem abs_firstMoment_le {width cap : ℝ} (hw : 0 ≤ width) {curve : ℝ → ℝ}
    (hc : ContinuousOn curve (Icc 0 width)) (bound : ∀ t ∈ Icc 0 width, |curve t| ≤ cap) :
    |∫ t in 0..width, t * curve t| ≤ cap * width ^ 2 / 2 := by
  have hint : IntervalIntegrable (fun t ↦ t * curve t) volume 0 width :=
    (continuousOn_id.mul hc).intervalIntegrable_of_Icc hw
  apply (intervalIntegral.abs_integral_le_integral_abs hw).trans
  calc
    _ ≤ ∫ t in 0..width, cap * t := intervalIntegral.integral_mono_on hw hint.abs
      ((continuous_const.mul continuous_id).intervalIntegrable ..) fun t ht ↦ by
        rw [abs_mul, abs_of_nonneg ht.1, mul_comm cap]
        exact mul_le_mul_of_nonneg_left (bound t ht) ht.1
    _ = _ := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-- A signed first moment lies between the sums of the two endpoint prices. Clip each cell at
the observation point before integrating the linear weight; empty cells need no field bound. -/
theorem firstMoment_mem_clipped_cell_sums {field : ℝ → ℝ} {width : ℝ} (cells : ℕ)
    (knots lower upper : ℕ → ℝ) (mono : Monotone knots) (start : knots 0 = 0)
    (hw : 0 ≤ width) (stop : width ≤ knots cells) (hc : ContinuousOn field (Icc 0 width))
    (bounds : ∀ j < cells, knots j < min (knots (j + 1)) width →
      ∀ t ∈ Icc (knots j) (min (knots (j + 1)) width), field t ∈ Icc (lower j) (upper j)) :
    let cut := fun j ↦ min (knots j) width
    let price := fun bound : ℕ → ℝ ↦ ∑ j ∈ range cells,
      bound j * ((cut (j + 1)) ^ 2 - (cut j) ^ 2) / 2
    (∫ t in 0..width, t * field t) ∈ Set.Icc (price lower) (price upper) := by
  let cut := fun j ↦ min (knots j) width
  have order : Monotone cut := mono.min monotone_const
  have first : cut 0 = 0 := by simp [cut, start, hw]
  have last : cut cells = width := min_eq_right stop
  have inc {j : ℕ} (hj : j < cells) : Icc (cut j) (cut (j + 1)) ⊆ Icc 0 width :=
    Icc_subset_Icc (first ▸ order (Nat.zero_le j)) (last ▸ order hj)
  have integ {j : ℕ} (hj : j < cells) : IntervalIntegrable (fun t ↦ t * field t) volume
      (cut j) (cut (j + 1)) :=
    (continuousOn_id.mul (hc.mono (inc hj))).intervalIntegrable_of_Icc (order (Nat.le_succ j))
  have step {j : ℕ} (hj : j < cells) :
      (∫ t in cut j..cut (j + 1), t * field t) ∈ Set.Icc
        (lower j * ((cut (j + 1)) ^ 2 - (cut j) ^ 2) / 2)
        (upper j * ((cut (j + 1)) ^ 2 - (cut j) ^ 2) / 2) := by
    by_cases active : knots j < min (knots (j + 1)) width
    · have onCell {t} (ht : t ∈ Icc (cut j) (cut (j + 1))) :=
        bounds j hj active t (by
          simpa only [cut, min_eq_left (active.trans_le (min_le_right ..)).le] using ht)
      have mass (bound : ℝ) : (∫ t in cut j..cut (j + 1), t * bound) =
          bound * ((cut (j + 1)) ^ 2 - (cut j) ^ 2) / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_id]; ring
      rw [← mass, ← mass]
      exact ⟨intervalIntegral.integral_mono_on (order (Nat.le_succ j))
          ((continuous_id.mul continuous_const).intervalIntegrable ..) (integ hj)
          (fun t ht ↦ mul_le_mul_of_nonneg_left (onCell ht).1 (inc hj ht).1),
        intervalIntegral.integral_mono_on (order (Nat.le_succ j)) (integ hj)
          ((continuous_id.mul continuous_const).intervalIntegrable ..)
          (fun t ht ↦ mul_le_mul_of_nonneg_left (onCell ht).2 (inc hj ht).1)⟩
    · have same : cut j = cut (j + 1) := le_antisymm (order (Nat.le_succ j))
          (le_min (le_of_not_gt active) (min_le_right ..))
      simp [same]
  have sum := intervalIntegral.sum_integral_adjacent_intervals (a := cut) (n := cells)
    (fun j hj ↦ integ hj)
  rw [first, last] at sum
  dsimp only
  rw [← sum]
  exact ⟨sum_le_sum (fun j hj ↦ (step (mem_range.mp hj)).1),
    sum_le_sum (fun j hj ↦ (step (mem_range.mp hj)).2)⟩

end PDE.Analysis
