import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.SingularIntegral
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ModeKernelMeasurability
import BoussinesqBlowup.Boundary.Stability.HolderLinear
import BoussinesqBlowup.Boundary.Stability.HolderEstimate
import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional

/-!
# A velocity approximation that integrates every convergent source

## Motivation

Can the prescribed modes use the same integral for transported vorticity and for Poisson errors?

## The idea

Extend the quadrant integral for each mode from its own convergence domain. The integral
representation of the finite sum then applies without any prior identification on the source.

## Main results

* `integralApproximation` (construction): an approximation with the prescribed modes and kernels.
* `integralApproximation_apply` (all): (4.50) for every source with integrable kernel products.

## Relations

Uses `PDE.Analysis.exists_linearMap_integral_mul` and
`VelocityApproximation.approx_eq_integral_kernel`.

## What stays open

The construction does not identify a different approximation outside its specified domain or
supply a mesh enclosure of the velocity remainder.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Boussinesq.BoundaryBlowup

/-- Finite weighted Hölder seminorm forces continuity on the open quadrant: the reciprocal
gap tends to zero and the radial weight is continuous and strictly positive there. -/
theorem continuousOn_of_weightedHolder_lt_top {j : Fin 3} {f : ℝ^2 → ℝ}
    (hf : weightedHolder j f < ⊤) : ContinuousOn f quadrant := by
  let C := (weightedHolder j f).toReal
  have hC : weightedHolder j f ≤ ENNReal.ofReal C := (ENNReal.ofReal_toReal hf.ne).ge
  have hw : ContinuousOn (fun y ↦ f y * holderWeight j y) quadrant := by
    intro x hx
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (g := fun y ↦
      C * (holderGap j (y - x))⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.dist_eq]
      rcases eq_or_ne y x with rfl | hne
      · simp [holderGap, anisotropicWeight]
      · rw [← div_eq_mul_inv, le_div_iff₀ (holderGap_pos j (sub_ne_zero.mpr hne))]
        simpa [abs_mul, abs_of_nonneg (holderGap_nonneg j _), C, ENNReal.toReal_nonneg] using
          abs_sub_mul_holderGap_le_of_weightedHolder_le hC hy hx
    · have hc : Continuous (fun y : ℝ^2 ↦ C * (holderGap j (y - x))⁻¹) := by
        simp only [holderGap, anisotropicWeight, inv_div]
        fun_prop
      simpa [ContinuousWithinAt, holderGap, anisotropicWeight] using
        hc.continuousWithinAt (s := quadrant) (x := x)
  have hp (x) (hx : x ∈ quadrant) := (holderWeight_pos j (ne_zero_of_mem_quadrant hx)).ne'
  exact (hw.div (fun x hx ↦ (differentiableAt_holderWeight j (ne_zero_of_mem_quadrant hx)
    ).continuousAt.continuousWithinAt) hp).congr fun x hx ↦ (mul_div_cancel_right₀ _ (hp x hx)).symm

namespace VelocityModeParameters

variable (p : VelocityModeParameters)

/-- Use the integral against each prescribed kernel wherever the product is integrable. -/
noncomputable def integralApproximation : VelocityApproximation where
  rank := p.rank
  functional i := (PDE.Analysis.exists_linearMap_integral_mul (volume.restrict quadrant)
    (p.kernel i)).choose
  kernel := p.kernel
  mode := p.mode

theorem integralApproximation_hasModes : p.integralApproximation.HasModes p :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem integralApproximation_functional (i : Fin p.rank) {ω : ℝ^2 → ℝ}
    (hi : IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant) :
    p.integralApproximation.functional i ω = ∫ y in quadrant, ω y * p.kernel i y :=
  (PDE.Analysis.exists_linearMap_integral_mul _ _).choose_spec ω hi

/-- At a fixed observation point the finite mode kernel pairs absolutely as soon as its
individual kernel products do. This applies equally to velocities, strain and shear. -/
theorem integrableOn_modeSum {ω : ℝ^2 → ℝ}
    (hi : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    (f : VelocityComponent) (x : ℝ^2) :
    IntegrableOn (fun y ↦ ω y * ∑ i, p.kernel i y * p.mode i f x) quadrant := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  exact integrable_finsetSum _ fun i _ ↦ (hi i).mul_const _

/-- Formula (4.50) for the constructed approximation. No oddness, finiteness of the energy,
or arbitrary value of a linear functional off its convergence domain enters this identity. -/
theorem integralApproximation_apply {ω : ℝ^2 → ℝ}
    (hi : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    (f : VelocityComponent) (x : ℝ^2) : p.integralApproximation.approx ω f x =
      ∫ y in quadrant, ω y * ∑ i, p.kernel i y * p.mode i f x :=
  p.integralApproximation.approx_eq_integral_kernel (fun i ↦ p.integralApproximation_functional i
    (hi i)) hi f

/-- The kernel budget (5.66) gives absolute convergence on every finite-energy source.
The Hölder part of the energy supplies measurability on the open quadrant. -/
theorem integrableOn_mul_kernel_of_energy (i : Fin p.rank) {ω : ℝ^2 → ℝ} {c : ℝ}
    (hc : ∫⁻ y in quadrant, ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal c)
    (hf : energy₃ ⟨ω, 0, 0⟩ < ⊤) :
    IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant := by
  have h := holderScale_mul_weightedHolder_le_energy₂ (⟨ω, 0, 0⟩ : PerturbationState) 0
  have hfin := h.trans_lt ((le_max_left ..).trans_lt hf)
  have hj : weightedHolder 0 ω < ⊤ := by
    by_contra! he
    change ENNReal.ofReal (holderScale 0) * weightedHolder 0 ω < ⊤ at hfin
    simp [top_unique he, holderScale] at hfin
  let E := (energy₃ ⟨ω, 0, 0⟩).toReal
  have hm := isOpen_quadrant.measurableSet
  exact (PDE.Analysis.integral_mul_of_cell_bounds volume (fun _ : Unit ↦ quadrant)
    (fun _ hy ↦ mem_iUnion.mpr ⟨(), hy⟩)
    (((continuousOn_of_weightedHolder_lt_top hj).aestronglyMeasurable hm).mul
      (p.measurable_kernel i).aestronglyMeasurable) (fun _ ↦ functionalWeight) (fun _ ↦ E)
    (fun _ ↦ c) (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ (ae_restrict_iff' hm).2
      (Eventually.of_forall fun y hy ↦ ⟨functionalWeight_pos hy, abs_mul_functionalWeight_le
        (ENNReal.ofReal_toReal hf.ne).ge ENNReal.toReal_nonneg hy⟩)) (fun _ ↦ hc)).1

/-- With the weighted kernel budget (5.66), the constructed pairing gives the actual integral
on every finite-energy source, even without oddness. This does not identify an arbitrary
previously supplied approximation. -/
theorem integralApproximation_functional_of_energy (i : Fin p.rank) {ω : ℝ^2 → ℝ} {c : ℝ}
    (hc : ∫⁻ y in quadrant, ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal c)
    (hf : energy₃ ⟨ω, 0, 0⟩ < ⊤) :
    p.integralApproximation.functional i ω = ∫ y in quadrant, ω y * p.kernel i y :=
  p.integralApproximation_functional i (p.integrableOn_mul_kernel_of_energy i hc hf)

end VelocityModeParameters

end Boussinesq.BoundaryBlowup
