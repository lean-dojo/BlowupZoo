module

public import PDE.Analysis.Calculus.Taylor.Vanishing
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Taylor bounds from one smooth branch

## Motivation
What does a smooth local representative control at a boundary point?

## The idea
The lower derivatives agree on the open set by locality and on its closure by continuity.
Apply Taylor on a closed ball to the branch, not to the joined function.

## Main results
* `exists_jet_bound_on_closure_of_branch` (all): one radius bound for all lower derivatives.

## Relations
Uses `norm_iteratedFDeriv_le_mul_pow_of_vanishing`.

## What stays open
This does not give an order-n derivative across the boundary.
-/

public section

open Filter Metric Set Topology

namespace PDE.Analysis

/-- Transfer the radial Taylor bounds through order `n - 1` from a smooth representative.
The two functions need only agree on the open set, whose closure contains the origin. -/
theorem exists_jet_bound_on_closure_of_branch {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {U : Set E} (hU : IsOpen U) (hz : (0 : E) ∈ closure U) (heq : EqOn f g U)
    {n : ℕ} (hf : ∀ j < n, Continuous (iteratedFDeriv ℝ j f)) (hg : ContDiff ℝ n g)
    (h0 : ∀ j < n, iteratedFDeriv ℝ j f 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A ≥ (0 : ℝ), ∀ j < n, ∀ x ∈ closure U, ‖x‖ ≤ r →
      ‖iteratedFDeriv ℝ j f x‖ ≤ A * ‖x‖ ^ (n - j) := by
  have same (j : ℕ) (hj : j < n) : EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g)
      (closure U) := by
    refine Set.EqOn.closure (fun x hx ↦ ?_) (hf j hj) (hg.continuous_iteratedFDeriv
      (by exact_mod_cast hj.le))
    have he : f =ᶠ[𝓝 x] g := mem_of_superset (hU.mem_nhds hx) (fun _ hy ↦ heq hy)
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds
  have hjet (j) (hj : j < n) : iteratedFDeriv ℝ j g 0 = 0 :=
    (same j hj hz).symm.trans (h0 j hj)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := n) le_rfl).continuousOn
  have hzB : (0 : E) ∈ closedBall 0 r := mem_closedBall_self hr
  refine ⟨A, (norm_nonneg _).trans (hA _ hzB), fun j hj x hx hxr ↦ ?_⟩
  rw [same j hj hx]
  exact norm_iteratedFDeriv_le_mul_pow_of_vanishing hg ((convex_closedBall ..).starConvex hzB)
    hjet hA hj.le (mem_closedBall_zero_iff.2 hxr)

end PDE.Analysis
