module

public import Upstream.PDEAtlas.Analysis.Integration.CommonEdge
public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.CellCorner

/-!
# A common derivative budget for stopped residual edges

## Motivation
Can the far interpolation in the rectangular residual check price the full stopped edge?

## The idea
Treat the initial mismatch and stopping jump as two atoms in addition to the time density.
Use the same spatial segment for each observation. Sum at fixed position before taking the
derivative bound, and keep both endpoint heights before taking the square root.

## Main results
* `FiniteRankData.prefixEdgePrice_le_common_root` (all): the exact stopped-edge consumer.

## Relations
Uses `PDE.Analysis.atomFlowMass_edge_le` and supplies the local-evolution term of
`Budgets.testsResidualEdge_of_prefix_bin`.

## What stays open
The archived height and derivative entries must include both atoms and the Poisson correction.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set PDE.Analysis

/-- The stopped prefix on one physical leg has the geometric price of the combined endpoint
heights and the combined slope. The masses are unsigned and all use the same time cutoff. -/
theorem FiniteRankData.prefixEdgePrice_le_common_root (D : FiniteRankData) (P : FrozenProfile)
    (coeff : D.Mode → ℝ) (hn : ∀ m, 0 ≤ coeff m) {time lo hi height deriv : ℝ}
    (ht : 0 ≤ time) (order : lo ≤ hi) (j : Fin 3) (point : ℝ → ℝ^2)
    (slope : D.Mode → ℝ → PerturbationState → ℝ)
    (flow : D.Mode → ℝ → PerturbationState) :
    let μ := volume.restrict (Ioc 0 time)
    let first m := D.solution m 0 - D.range P m
    let last := D.jump
    let value u (state : PerturbationState) :=
      state.component j (point u) * holderWeight j (point u)
    let mass m := atomFlowMass μ (first m) (last m) (flow m)
    (∀ m, ∀ u ∈ ({lo, hi} : Set ℝ), Integrable (fun s ↦ value u (flow m s)) μ) →
    (∀ m, ∀ state ∈ ({first m, last m} : Set PerturbationState),
      IntervalIntegrable (fun u ↦ slope m u state) volume lo hi) →
    (∀ m, Integrable (fun p : ℝ × ℝ ↦ slope m p.1 (flow m p.2))
      ((volume.restrict (Ioc lo hi)).prod μ)) →
    (∀ m, ∀ state ∈ ({first m, last m} : Set PerturbationState),
      |value lo state - value hi state| ≤ ∫ u in lo..hi, slope m u state) →
    (∀ m, ∀ᵐ s ∂μ, |value lo (flow m s) - value hi (flow m s)| ≤
      ∫ u in lo..hi, slope m u (flow m s)) →
    (∑ m, coeff m * (mass m (fun st ↦ |value lo st|) + mass m (fun st ↦ |value hi st|))) ≤
      height →
    (∀ u ∈ Icc lo hi, ∑ m, coeff m * mass m (slope m u) ≤ deriv) →
    D.prefixEdgePrice P coeff time j (point lo) (point hi) flow ≤
      √(height * deriv) * √(hi - lo) := by
  intro μ first last value mass hiEnds hiAtoms hiFlow hAtoms hFlow hheight hderiv
  let cost m := mass m (fun state ↦ |value lo state - value hi state|)
  have hc (m) : 0 ≤ cost m := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (integral_nonneg fun _ ↦ abs_nonneg _)
  have bounds (m) := atomFlowMass_edge_le order (first m) (last m) (flow m)
    (value lo) (value hi) (slope m) (hiEnds m lo (by simp)) (hiEnds m hi (by simp))
    (hiAtoms m _ (by simp)) (hiAtoms m _ (by simp)) (hiFlow m) (hAtoms m) (hFlow m)
  have hiSlope (m) : IntervalIntegrable (fun u ↦ mass m (slope m u)) volume lo hi :=
    ((hiAtoms m _ (by simp)).add (hiAtoms m _ (by simp))).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le order).2 (hiFlow m).integral_prod_left)
  have edge := sum_edge_le_common_root order cost (fun m ↦ mass m (fun st ↦ |value lo st|))
    (fun m ↦ mass m (fun st ↦ |value hi st|)) coeff (fun m u ↦ mass m (slope m u))
    hn hc (fun m ↦ (bounds m).1) (fun m ↦ (bounds m).2) hiSlope hheight hderiv
  simpa only [prefixEdgePrice, intervalIntegral.integral_of_le ht, cost, mass, atomFlowMass,
    μ, value, first, last] using edge

end Boussinesq.BoundaryBlowup
