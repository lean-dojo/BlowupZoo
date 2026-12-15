module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PDE.Analysis.Approximation.UniformGrid

/-!
# Bounding an integral with primitive values on a larger cell

## Motivation
When do two endpoint values bound the absolute integral on a moving subinterval?

## The idea
A continuous function with no zero in the open cell has constant sign there. Its
absolute integral is therefore the absolute increment of its primitive. Integrate
the majorant only after taking absolute values, then enlarge the integration range.

## Main results
* `integral_abs_eq_abs_primitive_sub` (all): exact unsigned mass on a cell with no interior zero.
* `abs_integral_le_sum_primitive_sub` (all): a finite majorant on a subinterval of that cell.
* `le_of_complementary_grid_costs` (all): bound two moving lengths with one subdivision index.
* `crossed_cost_le_max_iff` (all): compare two complete corner prices with the transposed grouping.

## Relations
Uses `intervalIntegral.integral_eq_sub_of_hasDerivAt` and `Approximation.exists_uniform_unit_cell`.

## What stays open
The pointwise majorants and the joint numerical budget depend on the application.
-/

public noncomputable section
open Set MeasureTheory
namespace PDE.Analysis

/-- The absolute mass equals the absolute change of primitive when the density does
not vanish inside the interval. It may vanish at either endpoint. -/
theorem integral_abs_eq_abs_primitive_sub {density primitive : ℝ → ℝ} {lo hi : ℝ}
    (ordered : lo ≤ hi) (cont : ContinuousOn density (Icc lo hi))
    (der : ∀ x ∈ Icc lo hi, HasDerivAt primitive (density x) x)
    (away : ∀ x ∈ Ioo lo hi, density x ≠ 0) :
    ∫ x in lo..hi, |density x| = |primitive hi - primitive lo| := by
  have signed := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (uIcc_of_le ordered ▸ der) ((uIcc_of_le ordered ▸ cont).intervalIntegrable)
  have pos := intervalIntegral.integral_nonneg_of_forall (μ := volume) ordered
    (fun x ↦ abs_nonneg (density x))
  rw [← signed]
  by_cases nonneg : ∀ x ∈ Ioo lo hi, 0 ≤ density x
  · have eq := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) ordered
      (fun x hx ↦ abs_of_nonneg (nonneg x hx))
    rw [← eq, abs_of_nonneg pos]
  · push Not at nonneg
    obtain ⟨x, hx, hneg⟩ := nonneg
    have nonpos (y : ℝ) (hy : y ∈ Ioo lo hi) : density y ≤ 0 := by
      by_contra! hpos
      obtain ⟨z, hz, hzero⟩ := isPreconnected_Ioo.intermediate_value hx hy
        (cont.mono Ioo_subset_Icc_self)
        (show 0 ∈ Icc (density x) (density y) from ⟨hneg.le, hpos.le⟩)
      exact away z hz hzero
    have eq := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) ordered
      (fun y hy ↦ abs_of_nonpos (nonpos y hy))
    rw [intervalIntegral.integral_neg] at eq
    rw [← neg_eq_iff_eq_neg.mpr eq, abs_neg, abs_of_nonneg pos]

/-- A bound on the physical density is needed only on the physical subinterval.
The primitive and sign checks apply to the whole enclosing mesh cell. -/
theorem abs_integral_le_sum_primitive_sub {ι : Type*} [Fintype ι] {g : ℝ → ℝ}
    {density primitive : ι → ℝ → ℝ} {weight : ι → ℝ} {lo left right hi : ℝ}
    (hlo : lo ≤ left) (ordered : left ≤ right) (hhi : right ≤ hi)
    (hg : IntervalIntegrable g volume left right) (hw : ∀ i, 0 ≤ weight i)
    (hc : ∀ i, ContinuousOn (density i) (Icc lo hi))
    (hd : ∀ i x, x ∈ Icc lo hi → HasDerivAt (primitive i) (density i x) x)
    (hz : ∀ i x, x ∈ Ioo lo hi → density i x ≠ 0)
    (bound : ∀ x ∈ Icc left right, |g x| ≤ ∑ i, weight i * |density i x|) :
    |∫ x in left..right, g x| ≤ ∑ i, weight i * |primitive i hi - primitive i lo| := by
  have outer := hlo.trans (ordered.trans hhi)
  have integrable (i : ι) : IntervalIntegrable (fun x ↦ |density i x|) volume lo hi :=
    (uIcc_of_le outer ▸ (hc i).abs).intervalIntegrable
  have inner (i : ι) : IntervalIntegrable (fun x ↦ |density i x|) volume left right :=
    (uIcc_of_le ordered ▸ ((hc i).abs.mono (Icc_subset_Icc hlo hhi))).intervalIntegrable
  refine (intervalIntegral.abs_integral_le_integral_abs ordered).trans ?_
  have isum : IntervalIntegrable (fun x ↦ ∑ i, weight i * |density i x|) volume left right := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
      (fun i _ ↦ (inner i).const_mul (weight i))
  refine (intervalIntegral.integral_mono_on ordered hg.norm isum bound).trans ?_
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (inner i).const_mul _]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    ← integral_abs_eq_abs_primitive_sub outer (hc i) (hd i) (hz i)]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval hlo ordered hhi
    (Filter.Eventually.of_forall fun x ↦ abs_nonneg (density i x)) (integrable i)) (hw i)

/-- If two nonnegative lengths share a total budget, monotone costs for them may
use opposite ends of the *same* grid cell. This includes both extreme lengths. -/
theorem le_of_complementary_grid_costs {count : ℕ} (hn : 0 < count)
    {total left right budget : ℝ} (ht : 0 < total) (hl : 0 ≤ left) (hr : 0 ≤ right)
    (hpair : left + right ≤ total) {cost : ℝ → ℝ → ℝ}
    (mono : ∀ a b c d, 0 ≤ a → 0 ≤ b → a ≤ c → b ≤ d → cost a b ≤ cost c d)
    (rows : ∀ i : Fin count, cost ((((i : ℕ) : ℝ) + 1) / count * total)
      ((1 - ((i : ℕ) : ℝ) / count) * total) ≤ budget) : cost left right ≤ budget := by
  obtain ⟨i, hcell⟩ := Approximation.exists_uniform_unit_cell count hn
    (x := left / total) ⟨div_nonneg hl ht.le, (div_le_one ht).mpr (by linarith)⟩
  have ha := (le_div_iff₀ ht).mp hcell.1
  have hb := (div_le_iff₀ ht).mp hcell.2
  refine (mono _ _ _ _ hl hr hb ?_).trans (rows i)
  rw [sub_mul, one_mul]
  linarith

/-- Compare a four-corner cost grouped by columns with the two costs grouped by rows,
using the same two profiles in forward or reflected order. The signs are checked after
summing all monomials, not by choosing a separate subdivision for each of them. -/
theorem crossed_cost_le_max_iff {ι : Type*} [Fintype ι] (ll lr ul ur first last : ι → ℝ) :
    (∑ i, ((ll i + ul i) * first i + (lr i + ur i) * last i)) ≤
      max (∑ i, ((ll i + lr i) * first i + (ul i + ur i) * last i))
        (∑ i, ((ll i + lr i) * last i + (ul i + ur i) * first i)) ↔
      (∑ i, (ul i - lr i) * (first i - last i)) ≤ 0 ∨
        (∑ i, (ll i - ur i) * (first i - last i)) ≤ 0 := by
  rw [le_max_iff]
  apply or_congr <;> rw [← sub_nonpos, ← Finset.sum_sub_distrib] <;> apply Iff.of_eq <;>
    apply congrArg (fun value : ℝ ↦ value ≤ 0) <;> apply Finset.sum_congr rfl <;> intros <;> ring

end PDE.Analysis
