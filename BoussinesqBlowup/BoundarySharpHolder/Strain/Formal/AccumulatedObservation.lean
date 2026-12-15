import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ObservationBlock
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ActiveModeDomain
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.StoppedPoisson
import Upstream.PDEAtlas.Analysis.Integration.ChannelCharges

/-!
# The finite-rank velocity approximation for the accumulated Poisson source

## Motivation
Can accumulated raw and weighted source heights price a velocity directly?

## The idea
Apply each mode kernel to the actual source. Point evaluation on its active time slices proves
exterior vanishing without demanding the same support from the envelope or the velocity.

## Main results
* `weighted_approx_le_of_cell_channels` (all): spend the actual source heights on their channels.
* `weighted_approx_modeErrorSum_le_of_accumulated_cells` (family): use the local-evolution envelope.

## Relations
Uses `VelocityModeParameters.weighted_approx_le_of_cell_charges`,
`PDE.Analysis.lintegral_mul_le_channel_charges` and
`SeparatedSolution.map_modeErrorSum_eq_of_slices`.

## What stays open
The archive must enclose the same kernels, source and observation.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- Use the raw and the weighted heights of the actual source, retaining each kernel channel
in its own cell. A directly verified source height need not dominate a coarser envelope. -/
theorem weighted_approx_le_of_cell_channels (p : VelocityModeParameters) {ι J : Type*}
    [Fintype ι] [Fintype J] (cell : ι → Set (ℝ^2)) (hm : ∀ c, MeasurableSet (cell c))
    {source : ℝ^2 → ℝ} (hs : AEStronglyMeasurable source (volume.restrict quadrant))
    (off : ∀ᵐ y ∂volume.restrict quadrant, y ∉ ⋃ c, cell c → source y = 0)
    (weight : ι → J → ℝ^2 → ℝ≥0∞) (density : Fin p.rank → ι → J → ℝ^2 → ℝ≥0∞)
    (height : ι → J → ℝ≥0) (charge : Fin p.rank → ι → J → ℝ≥0) (coeff : Fin p.rank → ℝ≥0)
    (hden : ∀ i c j, AEMeasurable (density i c j) ((volume.restrict quadrant).restrict (cell c)))
    (hheight : ∀ c j, ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c),
      ‖source y‖ₑ * weight c j y ≤ height c j)
    (hkernel : ∀ i c, ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c),
      ‖p.kernel i y‖ₑ ≤ ∑ j, weight c j y * density i c j y)
    (hmass : ∀ i c j, ∫⁻ y in cell c, density i c j y ∂volume.restrict quadrant ≤ charge i c j)
    (component : VelocityComponent) (x : ℝ^2) (W : ℝ)
    (block : ∀ i, ‖W * p.mode i component x‖ₑ ≤ coeff i) :
    ‖W * p.integralApproximation.approx source component x‖ₑ ≤
      ∑ i, (coeff i : ℝ≥0∞) * ∑ c, ∑ j, (height c j : ℝ≥0∞) * (charge i c j : ℝ≥0∞) := by
  let mass := fun i c ↦ ∑ j, height c j * charge i c j
  apply le_trans (p.weighted_approx_le_of_cell_charges cell hm off
    (fun i ↦ hs.mul (p.measurable_kernel i).aestronglyMeasurable) mass coeff ?_ component x W block)
  · simp [mass]
  intro i c
  simp only [mass, ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, eNorm_mul]
  exact PDE.Analysis.lintegral_mul_le_channel_charges (weight c) (density i c) (height c)
    (charge i c) (hden i c) (hheight c) (hkernel i c) (hmass i c)

end Boussinesq.BoundaryBlowup.VelocityModeParameters

namespace Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution

/-- Price the finite-rank velocity approximation of the assembled Poisson source from the
accumulated raw and weighted heights. Outside the source cells only active slices need to
vanish; neither the envelope nor the observed velocity is required to vanish there. -/
theorem weighted_approx_modeErrorSum_le_of_accumulated_cells {P : FrozenProfile}
    {D : FiniteRankData} (R : D.SeparatedSolution) {b : LocalEvolutionBudget D}
    (hL : LocalEvolutionBounds P D b) (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k)) {a : D.Mode → ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) {C : D.Mode → ℝ} (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) (p : VelocityModeParameters)
    {ι J : Type*} [Fintype ι] [Fintype J] (cell : ι → Set (ℝ^2))
    (hm : ∀ c, MeasurableSet (cell c))
    (slices : ∀ y ∈ quadrant, y ∉ ⋃ c, cell c → ∀ m, ∀ s ∈ Ioo 0 t, s < D.stoppingTime m →
      D.modeErrorRemainder m s y = 0) (weight : ι → J → ℝ^2 → ℝ≥0∞)
    (density : Fin p.rank → ι → J → ℝ^2 → ℝ≥0∞) (height : ι → J → ℝ≥0)
    (charge : Fin p.rank → ι → J → ℝ≥0) (coeff : Fin p.rank → ℝ≥0)
    (hden : ∀ i c j, AEMeasurable (density i c j) ((volume.restrict quadrant).restrict (cell c)))
    (hheight : ∀ c j, ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c),
      b.modeErrorEnvelope C 0 y * weight c j y ≤ height c j)
    (hkernel : ∀ i c, ∀ᵐ y ∂(volume.restrict quadrant).restrict (cell c),
      ‖p.kernel i y‖ₑ ≤ ∑ j, weight c j y * density i c j y)
    (hmass : ∀ i c j, ∫⁻ y in cell c, density i c j y ∂volume.restrict quadrant ≤ charge i c j)
    (component : VelocityComponent) (x : ℝ^2) (W : ℝ)
    (block : ∀ i, ‖W * p.mode i component x‖ₑ ≤ coeff i) :
    ‖W * p.integralApproximation.approx (D.modeErrorSum a t) component x‖ₑ ≤
      ∑ i, (coeff i : ℝ≥0∞) * ∑ c, ∑ j, (height c j : ℝ≥0∞) * (charge i c j : ℝ≥0∞) := by
  classical
  have env : ∀ᵐ y ∂volume.restrict quadrant,
      ‖D.modeErrorSum a t y‖ₑ ≤ b.modeErrorEnvelope C 0 y := by
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_quadrant.measurableSet] with y hy
    have bound := R.enorm_iteratedFDeriv_modeErrorSum_le hL hreg hnum ht hC hc 0 hy.2
    rwa [show ((0 : Fin 2) : ℕ) = 0 from rfl, ← ofReal_norm, norm_iteratedFDeriv_zero,
      ofReal_norm] at bound
  have off : ∀ᵐ y ∂volume.restrict quadrant, y ∉ ⋃ c, cell c → D.modeErrorSum a t y = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) isOpen_quadrant.measurableSet] with y hy hout
    apply R.map_modeErrorSum_eq_of_slices hreg hnum ht hc (LinearMap.proj y) 0
    intro m s hs
    change D.modeErrorRemainder m s y = 0
    by_cases hstop : s < D.stoppingTime m
    · exact slices y hy hout m s hs hstop
    · rw [D.modeErrorRemainder_eq_zero_after_stop m (le_of_not_gt hstop)]; rfl
  apply p.weighted_approx_le_of_cell_channels cell hm
    (R.contDiff_modeErrorSum hreg hnum ht hc).continuous.measurable.aestronglyMeasurable
    off weight density height charge coeff hden _ hkernel hmass component x W block
  intro c j
  filter_upwards [ae_restrict_of_ae env, hheight c j] with y hy hb
  exact (mul_le_mul' hy le_rfl).trans hb

end Boussinesq.BoundaryBlowup.FiniteRankData.SeparatedSolution
