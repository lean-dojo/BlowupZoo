module

public import Upstream.PDEAtlas.Analysis.Integration.CappedObservations

/-!
# A strict bound on finitely many integral observations

## Motivation
When does strictness for continuous coefficient histories imply a strict integral bound?

## The idea
A single strict allowance is closed under approximation. Test the measurable sign of each
kernel to recover its entire absolute integral without assuming a continuous maximizer.

## Main results
* `sum_integral_abs_lt_iff_continuous_margin` (all): one observation, no atomic terms.

## Relations
Uses `mem_closed_of_continuous_observations` for the order-zero Duhamel sums.

## What stays open
No common allowance over different spatial points or times follows from this result.
-/

@[expose] public noncomputable section

namespace PDE.Analysis
open MeasureTheory Set

/-- A strict joint price is equivalent to one subthreshold allowance for all capped continuous
observations. The continuous histories need not attain the price. -/
theorem sum_integral_abs_lt_iff_continuous_margin {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] {μ : Measure X} {k : ι → X → ℝ}
    (hk : ∀ m, Integrable (k m) μ) {c : ι → ℝ} (hc : ∀ m, 0 ≤ c m) {K : ℝ} :
    (∑ m, c m * ∫ x, |k m x| ∂μ) < K ↔ ∃ L < K, ∀ b : ι → X → ℝ,
      (∀ m, Continuous (b m)) → (∀ m x, |b m x| ≤ c m) →
      |∑ m, ∫ x, b m x * k m x ∂μ| ≤ L := by
  constructor
  · intro h
    refine ⟨_, h, fun b hb hbc ↦ (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)⟩
    intro m _
    rw [← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono ((hk m).bdd_mul (hb m).aestronglyMeasurable (.of_forall (hbc m))).abs
      ((hk m).abs.const_mul _)
    intro x
    change |b m x * k m x| ≤ c m * |k m x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbc m x) (abs_nonneg _)
  · rintro ⟨L, hL, h⟩
    let charge m (y : ℝ) := if 0 ≤ y then c m else -c m
    let a m x := charge m (k m x)
    have hm m : Measurable (charge m) := measurable_const.ite measurableSet_Ici measurable_const
    have hac m x : |a m x| ≤ c m := by simp [a, charge, apply_ite abs, abs_of_nonneg (hc m)]
    let A : Set (ι → ℝ) := {v | |∑ m, v m| ≤ L}
    have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
    have draw := mem_closed_of_continuous_observations (a := a) hk
      (fun m ↦ ((hm m).comp_aemeasurable (hk m).1.aemeasurable).aestronglyMeasurable)
      hc hac (κ := Fin 0) (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) hA
    have hh : |∑ m, ∫ x, a m x * k m x ∂μ| ≤ L := by
      simpa only [A, mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using
        draw (fun b hb hbc ↦ by simpa [A] using h b hb hbc)
    have he m x : a m x * k m x = c m * |k m x| := by
      by_cases hp : 0 ≤ k m x
      · simp [a, charge, hp, abs_of_nonneg hp]
      · simp [a, charge, hp, abs_of_neg (lt_of_not_ge hp)]
    simp_rw [he, integral_const_mul] at hh
    exact (le_abs_self _).trans_lt (hh.trans_lt hL)

end PDE.Analysis
