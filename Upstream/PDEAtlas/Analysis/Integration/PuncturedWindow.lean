import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarPrincipalValue

/-!
# Principal values on a punctured window

## Motivation
Which deletion of a small disk gives the same limit, and how does a weight enter?

## The idea
Spheres of positive radius have zero volume. Subtract the integrable commutator on the
window from the frozen-weight truncation before passing to the limit.

## Main results
* `HasPrincipalValueAt.tendsto_diff_ball` (all): integrals outside open balls.
* `HasPrincipalValueAt.weighted_window` (all): freezing any weight on a measurable planar window.

## Relations
Uses `hasPrincipalValueAt_of_integrable`; supplies `vertical_shears_on_windows`.

## What stays open
Neither assertion estimates the size of a commutator.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric PDE.Common PDE.Analysis

/-- The boundary of every sufficiently small positive truncating ball is null. -/
theorem PDE.Analysis.HasPrincipalValueAt.tendsto_diff_ball {n : ℕ}
    {U : Set (ℝ^n)} {K : ℝ^n → ℝ^n → ℝ} {f : ℝ^n → ℝ} {x : ℝ^n} {v : ℝ}
    (h : HasPrincipalValueAt U K f x v) :
    Tendsto (fun ε ↦ ∫ y in U \ ball x ε, K x y * f y) (𝓝[>] 0) (𝓝 v) := by
  apply h.2.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold principalValueTruncation
  refine setIntegral_congr_set (eventuallyEqSet_iff.2 ?_)
  have hnull := Measure.addHaar_sphere_of_ne_zero volume x (ne_of_gt hε)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy
  simp only [mem_sphere, dist_eq_norm, norm_sub_rev y x] at hy
  simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_eq_norm,
    norm_sub_rev y x, not_lt]
  exact and_congr_right' ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm hy)⟩

/-- Freezing a weight before a local principal value uses only its commutator on the window. -/
theorem PDE.Analysis.HasPrincipalValueAt.weighted_window {S : Set (ℝ^2)} {K : ℝ^2 → ℝ^2 → ℝ}
    {W w : ℝ^2 → ℝ} {x : ℝ^2} {v : ℝ} (h : HasPrincipalValueAt S K W x v)
    (hS : MeasurableSet S) (hc : IntegrableOn (fun y ↦ K x y * ((w x - w y) * W y)) S) :
    HasPrincipalValueAt S K (fun y ↦ w y * W y) x
      (w x * v - ∫ y in S, K x y * ((w x - w y) * W y)) := by
  let G := fun y ↦ K x y * ((w x - w y) * W y)
  have hh := PotentialTheory.Planar.hasPrincipalValueAt_of_integrable (x := x)
    (K := fun _ _ ↦ (1 : ℝ)) (f := S.indicator G)
    (by simpa only [one_mul] using hc.integrable_indicator hS)
  have hlim := (h.2.const_mul (w x)).sub hh.2
  simp only [principalValueTruncation, one_mul, univ_inter, setIntegral_indicator hS,
    integral_indicator hS] at hlim
  have heq : (fun y ↦ K x y * (w y * W y)) = (fun y ↦ w x * (K x y * W y) - G y) := by
    funext y; dsimp [G]; ring
  constructor
  · filter_upwards [h.1] with ε hi
    rw [heq]
    exact (hi.const_mul _).sub (hc.mono_set inter_subset_left)
  · apply hlim.congr'
    filter_upwards [h.1] with ε hi
    rw [inter_comm _ S, ← integral_const_mul, ← integral_sub (hi.const_mul (w x))
      (hc.mono_set inter_subset_left), principalValueTruncation, heq]
