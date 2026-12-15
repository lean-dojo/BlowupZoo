module

public import BoussinesqBlowup.Boundary.FiniteRank.Bounds
public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import Upstream.PDEAtlas.Analysis.Integration.StrictObservation
public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.Corrections
import BoussinesqBlowup.Boundary.FiniteRank.NearField

/-!
# Testing the stored range on the support square

## Motivation
Where does the order-zero table have to be strictly below the bootstrap threshold?

## The idea
Use the order-zero derivative bound inside the support and zero outside, where the actual
corrected mode vanishes. Cancel the positive normalization in the joint range row.

## Main results
* `Budgets.orderZero_lt_of_range` (all): a strict table check on the support suffices.

* `FiniteRankData.orderZero_lt_iff_continuous_margin` (all): the physical fixed-observation test.

* `FiniteRankData.SeparatedSolution.orderZero_closedBox_iff_continuous_horizon` (family):
  all independently capped continuous histories through a fixed terminal time.

## Relations
Uses `FiniteRankData.orderZero_lt_of_budgets`, using only the order-zero projections of
`SpaceTimeBounds.derivative_le`, `SpaceTimeBounds.derivative_nonneg` and `NumericalBounds.range_ge`.

## What stays open
The comparison with the threshold is a numerical inequality, not a consequence of a bound
on the assembled solution for the realized coefficient history.
-/

@[expose] public noncomputable section

open MeasureTheory Set ENNReal
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup

/-- A strict comparison of the stored range on the support square suffices for order zero
at every time. No bound on the stored table is needed outside the physical support. -/
theorem Budgets.orderZero_lt_of_range {P : FrozenProfile} {D : FiniteRankData}
    (B : Budgets D) (hs : SpaceTimeSpec P D B.spaceTime)
    (hder : ∀ m j, ∀ x ∈ boxRegion B.spaceTime.support,
      ∫⁻ s in Ioi 0, ‖iteratedFDeriv ℝ 0 ((D.solution m s).component j) x‖ₑ ≤
        ENNReal.ofReal (B.spaceTime.derivative m j 0 x))
    (hpos : ∀ m j, ∀ x ∈ boxRegion B.spaceTime.support, 0 ≤ B.spaceTime.derivative m j 0 x)
    (hrange : ∀ j, ∀ x ∈ boxRegion B.spaceTime.support, energyThreshold *
      ∑ m, B.spaceTime.coefficient m * B.spaceTime.derivative m j 0 x ≤
        B.finiteRankNonlinear.range j x)
    (hcap : ∀ j, ∀ x ∈ boxRegion B.spaceTime.support,
      B.finiteRankNonlinear.range j x < 100 * energyThreshold)
    (hc : ∀ m, 0 ≤ B.spaceTime.coefficient m) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    ∑ m, B.spaceTime.coefficient m * (∫ s in 0..t, |(D.solution m s).component j x|) < 100 := by
  classical
  let d := fun m j x ↦ if x ∈ boxRegion B.spaceTime.support then
    B.spaceTime.derivative m j 0 x else 0
  apply D.orderZero_lt_of_budgets hs hc (B := d) _ _ _ ht j hx
  · intro m j x hx
    by_cases hin : x ∈ boxRegion B.spaceTime.support
    · rw [show d m j x = _ from ite_eq_left hin]
      refine le_trans (le_of_eq ?_) (hder m j x hin)
      exact lintegral_congr fun s ↦ by
        rw [← ofReal_norm, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    · have hout : B.spaceTime.support < |x 0| ∨ B.spaceTime.support < x 1 := by
        rw [abs_of_pos hx.1]
        by_cases ha : x 0 ≤ B.spaceTime.support
        · exact Or.inr (lt_of_not_ge fun hb ↦ hin ⟨hx, ha, hb⟩)
        · exact Or.inl (lt_of_not_ge ha)
      rw [show d m j x = 0 from ite_eq_right hin]
      have hz : (∫⁻ s in Ioi 0, ENNReal.ofReal |(D.solution m s).component j x|) = 0 := by
        apply setLIntegral_eq_zero measurableSet_Ioi
        intro s h
        simp [hs.support.2 m s j x (le_of_lt h) hx.2.le hout]
      simp [hz]
  · intro m j x
    by_cases h : x ∈ boxRegion B.spaceTime.support
    · simpa only [d, ite_eq_left h] using hpos m j x h
    · simp [d, h]
  · intro j x hx
    by_cases hin : x ∈ boxRegion B.spaceTime.support
    · have hh := (hrange j x hin).trans_lt (hcap j x hin)
      rw [mul_comm (100 : ℝ) energyThreshold] at hh
      simpa only [d, ite_eq_left hin] using (mul_lt_mul_iff_right₀ energyThreshold_pos).1 hh
    · simp [d, hin]

open PDE.Analysis PDE.Analysis.Evolution

/-- At a fixed observation, the strict order-zero price is equivalent to a common
subthreshold bound on the actual Duhamel sums of independently capped continuous histories. -/
theorem FiniteRankData.orderZero_lt_iff_continuous_margin {P : FrozenProfile} {D : FiniteRankData}
    {b : SpaceTimeBudget D} (hs : SpaceTimeSpec P D b) {t K : ℝ} (ht : 0 ≤ t)
    {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m) (j : Fin 3) (x : ℝ^2) :
    (∑ m, c m * ∫ s in 0..t, |(D.solution m s).component j x|) < K ↔
      ∃ L < K, ∀ a : D.Mode → ℝ → ℝ, (∀ m, Continuous (a m)) → (∀ m s, |a m s| ≤ c m) →
        |(D.duhamelSum a t).component j x| ≤ L := by
  let G m s := (D.solution m s).component j x
  have hi (m) : Integrable (fun s ↦ G m (t-s)) (volume.restrict (Ioc 0 t)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    simpa only [sub_self, sub_zero] using
      (((hs.hasDerivWithJump m j x).intervalIntegrable ht).comp_sub_left t).symm
  have rev m : (∫ s in Ioc 0 t, |G m (t-s)|) = ∫ s in 0..t, |G m s| := by
    rw [← intervalIntegral.integral_of_le ht]
    simpa only [sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left (f := fun s ↦ |G m s|) (a := 0) (b := t) t)
  simpa only [rev, FiniteRankData.duhamelSum, PerturbationState.sum_component, Finset.sum_apply,
    duhamel_component, intervalIntegral.integral_of_le ht, G] using
      (sum_integral_abs_lt_iff_continuous_margin (K := K) hi hc)

open PDE.Analysis

/-- Strictness of the absolute terminal prices on the closed support is equivalent to a
common spatial bound through that finite time for all independently capped continuous
histories. Spatial continuity of each tested Duhamel sum includes the wall in the converse. -/
theorem FiniteRankData.SeparatedSolution.orderZero_closedBox_iff_continuous_horizon
    {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D} (R : D.SeparatedSolution)
    (hs : SpaceTimeSpec P D b) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 < B) (j : Fin 3)
    {c : D.Mode → ℝ} (hc : ∀ m, 0 ≤ c m) :
    (∀ x ∈ coordinateRectangle (-b.support) b.support 0 b.support,
      ∑ m, c m * (∫ s in 0..t, |(D.solution m s).component j x|) < B) ↔
    ∃ M < B, ∀ u ∈ Icc 0 t, ∀ a : D.Mode → ℝ → ℝ, (∀ m, Continuous (a m)) →
      (∀ m s, |a m s| ≤ c m) →
      supNormOn upperHalfPlane ((D.duhamelSum a u).component j) ≤ ENNReal.ofReal M := by
  constructor
  · intro h
    obtain ⟨M, hM, hb⟩ := R.exists_uniform_supNormOn_lt_of_orderZero hs ht hB j hc h
    exact ⟨M, hM, fun u hu a _ ha ↦ hb u hu a (fun m s _ ↦ ha m s)⟩
  · rintro ⟨M, hM, hall⟩ x hx
    apply (D.orderZero_lt_iff_continuous_margin hs ht hc j x).2
    refine ⟨max 0 M, max_lt hB hM, fun a ha hcap ↦ ?_⟩
    let f := (D.duhamelSum a t).component j
    have hf : Continuous f := by
      dsimp only [f]
      rw [R.duhamelSum_component_eq ht (fun m ↦ (ha m).continuousOn) j]
      exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (R.differentiable_field m k j).continuous
    have hclosed : IsClosed {y | |f y| ≤ max 0 M} := isClosed_le hf.abs continuous_const
    have hext : upperHalfPlane ⊆ {y | |f y| ≤ max 0 M} := by
      intro y hy
      have h := (le_iSup₂ (f := fun y (_ : y ∈ upperHalfPlane) ↦ ‖f y‖ₑ) y hy).trans
        (hall t ⟨ht, le_rfl⟩ a ha hcap)
      rw [Real.eNorm_eq_ofReal_abs] at h
      exact (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 M)).mp
        (h.trans (ENNReal.ofReal_le_ofReal (le_max_right 0 M)))
    apply closure_minimal hext hclosed
    rw [Boussinesq.closure_upperHalfPlane]
    exact hx.2.1

end Boussinesq.BoundaryBlowup
