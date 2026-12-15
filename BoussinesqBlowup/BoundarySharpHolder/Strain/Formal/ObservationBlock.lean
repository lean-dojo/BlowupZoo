import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.KernelFunctional
import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.ModeSlab

/-!
# Observing a compact source on one spatial block

## Motivation
What does a table of absolute mode charges imply about the velocity at a particular point?

## The idea
Integrate the absolute kernel product over the source cells, using zero extension only for
the source. Multiply each result by its own weighted mode coefficient before summing.

## Main results
* `weighted_approx_le_of_cell_charges` (all): one block price for the canonical observation.
* `stopped_approx_le_of_coefficients` (all): integrate the observation on a stopped cubic slab.
* `stopped_approx_le_of_cell_charges` (all): use the cell prices of all four derivative sources.

## Relations
Uses `VelocityModeParameters.integralApproximation_functional` and `lintegral_iUnion_le`.

## What stays open
Identifying the cell charges and coefficient bounds with a particular stored history.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- A finite cover of the support of the source suffices to price its canonical velocity.
The observation point need not lie in that cover. Each mode is charged on its own cells
before multiplication by its weighted coefficient on the observation block. -/
theorem weighted_approx_le_of_cell_charges (p : VelocityModeParameters) {ι : Type*} [Fintype ι]
    (cell : ι → Set (ℝ^2)) (hm : ∀ c, MeasurableSet (cell c)) {ω : ℝ^2 → ℝ}
    (hoff : ∀ᵐ y ∂volume.restrict quadrant, y ∉ ⋃ c, cell c → ω y = 0)
    (meas : ∀ i, AEStronglyMeasurable (fun y ↦ ω y * p.kernel i y) (volume.restrict quadrant))
    (mass : Fin p.rank → ι → ℝ≥0) (coeff : Fin p.rank → ℝ≥0)
    (charges : ∀ i c, ∫⁻ y in cell c, ‖ω y * p.kernel i y‖ₑ ∂volume.restrict quadrant ≤ mass i c)
    (component : VelocityComponent) (x : ℝ^2) (weight : ℝ)
    (block : ∀ i, ‖weight * p.mode i component x‖ₑ ≤ coeff i) :
    ‖weight * p.integralApproximation.approx ω component x‖ₑ ≤
      ∑ i, (coeff i : ℝ≥0∞) * ∑ c, (mass i c : ℝ≥0∞) := by
  classical
  have bound (i : Fin p.rank) : ∫⁻ y in quadrant, ‖ω y * p.kernel i y‖ₑ ≤
      ∑ c, (mass i c : ℝ≥0∞) := by
    let obs := fun y ↦ ‖ω y * p.kernel i y‖ₑ
    have ident : obs =ᵐ[volume.restrict quadrant] (⋃ c, cell c).indicator obs := by
      filter_upwards [hoff] with y hy
      by_cases inside : y ∈ ⋃ c, cell c
      · simp [inside]
      · simp [inside, obs, hy inside]
    change ∫⁻ y in quadrant, obs y ≤ _
    rw [lintegral_congr_ae ident, lintegral_indicator (MeasurableSet.iUnion hm)]
    apply (lintegral_iUnion_le cell obs).trans
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun c _ ↦ charges i c
  change ‖weight * ∑ i, p.integralApproximation.functional i ω * p.mode i component x‖ₑ ≤ _
  rw [Finset.mul_sum]
  apply (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [mul_left_comm, mul_comm (p.integralApproximation.functional i ω), eNorm_mul]
  apply mul_le_mul' (block i)
  have hi : IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant :=
    ⟨meas i, (bound i).trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.coe_lt_top)⟩
  rw [p.integralApproximation_functional i hi]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (bound i)

end Boussinesq.BoundaryBlowup.VelocityModeParameters

namespace Boussinesq.BoundaryBlowup.VelocityApproximation

/-- The observation of a cubic source is exactly the cubic of its four signed observations.
Consequently the same four absolute moments price an arbitrary bounded, integrable history
on a stopped slab, not just constant coefficients or a full slab. -/
theorem stopped_approx_le_of_coefficients (A : VelocityApproximation)
    (component : VelocityComponent) (x : ℝ^2) (weight : ℝ) (source : Fin 4 → ℝ^2 → ℝ)
    (price : Fin 4 → ℝ)
    (history : ℝ → ℝ) {left right height : ℝ} (hl : -((modeSlabMoment 0 : ℝ) / 2) ≤ left)
    (hlr : left ≤ right) (hr : right ≤ ((modeSlabMoment 0 : ℝ) / 2)) (hh : 0 ≤ height)
    (hc : ∀ k, |weight * A.approx (source k) component x| ≤ price k)
    (hw : ∀ s ∈ Icc left right, |history s| ≤ height)
    (hi : IntervalIntegrable history volume left right) :
    let basis := fun (s : ℝ) (k : Fin 4) ↦ s ^ (k : ℕ) / (k : ℕ).factorial
    (∫ s in left..right,
      |history s * (weight * A.approx (∑ k, basis s k • source k) component x)|) ≤
      ∑ k, (height * price k) * (modeSlabMoment k : ℝ) := by
  classical
  intro basis
  let obs : (ℝ^2 → ℝ) →ₗ[ℝ] ℝ := ∑ i, (weight * A.mode i component x) • A.functional i
  have eval (ω : ℝ^2 → ℝ) : obs ω = weight * A.approx ω component x := by
    simp [obs, VelocityApproximation.approx, Finset.mul_sum, smul_eq_mul, mul_assoc, mul_comm]
  have expand (s : ℝ) : weight * A.approx (∑ k, basis s k • source k) component x =
      ∑ k, obs (source k) * basis s k := by
    rw [← eval]
    simp [map_sum, smul_eq_mul, mul_comm]
  simp_rw [expand]
  apply modeCubic_stopped_price _ price history hl hlr hr hh (fun k ↦ eval (source k) ▸ hc k) hw
  apply hi.mul_continuousOn
  apply Continuous.continuousOn
  fun_prop

end Boussinesq.BoundaryBlowup.VelocityApproximation

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- Cell charges of the four source derivatives price the actual stopped observation. The
observation weights stay fixed while each derivative source pays its own kernel integrals. -/
theorem stopped_approx_le_of_cell_charges (p : VelocityModeParameters) {ι : Type*} [Fintype ι]
    (cell : ι → Set (ℝ^2)) (hm : ∀ c, MeasurableSet (cell c)) (source : Fin 4 → ℝ^2 → ℝ)
    (hoff : ∀ k, ∀ᵐ y ∂volume.restrict quadrant, y ∉ ⋃ c, cell c → source k y = 0)
    (meas : ∀ k, AEStronglyMeasurable (source k) (volume.restrict quadrant))
    (mass : Fin 4 → Fin p.rank → ι → ℝ≥0) (coeff : Fin p.rank → ℝ≥0)
    (charges : ∀ k i c, ∫⁻ y in cell c, ‖source k y * p.kernel i y‖ₑ ∂volume.restrict quadrant ≤
      mass k i c) (component : VelocityComponent) (x : ℝ^2) (weight : ℝ)
    (block : ∀ i, ‖weight * p.mode i component x‖ₑ ≤ coeff i)
    (history : ℝ → ℝ) {left right height : ℝ} (hl : -((modeSlabMoment 0 : ℝ) / 2) ≤ left)
    (hlr : left ≤ right) (hr : right ≤ ((modeSlabMoment 0 : ℝ) / 2)) (hh : 0 ≤ height)
    (hw : ∀ s ∈ Icc left right, |history s| ≤ height)
    (hi : IntervalIntegrable history volume left right) :
    let basis := fun (s : ℝ) (k : Fin 4) ↦ s ^ (k : ℕ) / (k : ℕ).factorial
    let price := fun k ↦ ∑ i, coeff i * ∑ c, mass k i c
    (∫ s in left..right, |history s *
      (weight * p.integralApproximation.approx (∑ k, basis s k • source k) component x)|) ≤
      ∑ k, (height * (price k : ℝ)) * (modeSlabMoment k : ℝ) := by
  intro basis price
  apply p.integralApproximation.stopped_approx_le_of_coefficients component x weight source
    (fun k ↦ (price k : ℝ)) history hl hlr hr hh _ hw hi
  intro k
  have hb : ‖weight * p.integralApproximation.approx (source k) component x‖ₑ ≤
      (price k : ℝ≥0∞) := by
    simpa [price] using p.weighted_approx_le_of_cell_charges cell hm (hoff k)
      (fun i ↦ (meas k).mul (p.measurable_kernel i).aestronglyMeasurable) (mass k) coeff
      (charges k) component x weight block
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_mono (by simp) hb

end Boussinesq.BoundaryBlowup.VelocityModeParameters
