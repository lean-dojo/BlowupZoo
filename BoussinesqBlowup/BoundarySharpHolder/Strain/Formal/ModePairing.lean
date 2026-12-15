import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.AnnularPairing
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShiftedPairing
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.KernelFunctional

/-!
# The convergence domain of the prescribed approximation

## Motivation
Does (4.50) hold for the elliptic-weighted Poisson errors, without finite energy?

## The idea
At zero and infinity subtract the two integrable neighboring levels. Elsewhere apply (5.66)
on a bounded annulus to their difference, without integrating either level on its own.

## Main results
* `VelocityModeParameters.integrableOn_mul_kernel_of_elliptic` (all): absolute convergence.
* `VelocityModeParameters.integralApproximation_apply_of_elliptic` (all): the integral formula.

## Relations
Uses `integrableAtFilter_mul_boundaryLevelKernel` and `integralApproximation_apply`.

## What stays open
Qualitative integrability supplies none of the four sharp velocity-remainder estimates.
-/

open MeasureTheory Set Filter
open scoped Topology
namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- Each prescribed kernel pairs absolutely with every measurable source of finite
elliptic norm if its own (5.66) budget is finite. No positivity of the cutoff widths is needed. -/
theorem integrableOn_mul_kernel_of_elliptic (p : VelocityModeParameters) (i : Fin p.rank)
    {f : ℝ^2 → ℝ} (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤) {c : ℝ}
    (hb : ∫⁻ y in quadrant, ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤
      ENNReal.ofReal c) :
    IntegrableOn (fun y ↦ f y * p.kernel i y) quadrant := by
  let Ends (k : ℝ^2 → ℝ) := IntegrableAtFilter (fun y ↦ f y * k y)
    (𝓝 0 ⊔ cocompact _) (volume.restrict quadrant)
  have boundary {component : VelocityComponent} (hc : component = .u ∨ component = .ux)
      {n : ℕ} (xs : Fin (n + 2) → ℝ) (ts : Fin n → ℝ) (j : Fin (n + 1)) :
      Ends (fun y ↦ boundaryLevelKernel component xs ts j.castSucc y -
        boundaryLevelKernel component xs ts j.succ y) := by
    simp only [Ends, mul_sub]
    exact
      (integrableAtFilter_mul_boundaryLevelKernel hf hfin hc xs ts j.castSucc).sub
        (integrableAtFilter_mul_boundaryLevelKernel hf hfin hc xs ts j.succ)
  have combine {m n : ℕ} {a : Fin m → ℝ^2 → ℝ} {b : Fin n → ℝ^2 → ℝ}
      (ha : ∀ j, Ends (a j)) (hb : ∀ j, Ends (b j)) (j : Fin (m + n)) :
      Ends (Fin.addCases (motive := fun _ ↦ ℝ^2 → ℝ) a b j) := by
    cases j using Fin.addCases <;> simp [ha, hb]
  have ends : Ends (p.kernel i) := combine (a := p.farKernel)
    (fun j ↦ (p.integrableOn_mul_farKernel j hf hfin).integrableAtFilter _)
    (combine (fun _ ↦ (integrableOn_mul_originKernel_of_elliptic hf hfin).integrableAtFilter _)
      (combine (a := p.uxKernel) (b := p.uKernel) (boundary (Or.inr rfl) _ _)
        (boundary (Or.inl rfl) _ _))) i
  obtain ⟨hzero, htail⟩ := IntegrableAtFilter.sup_iff.mp ends
  refine integrable_iff_integrableAtFilter_cocompact.mpr ⟨htail, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact hzero
  let S := (fun y : ℝ^2 ↦ ‖y‖) ⁻¹' Ioo (‖x‖ / 2) (‖x‖ + 1)
  have hopen : IsOpen S := isOpen_Ioo.preimage continuous_norm
  have hp := norm_pos_iff.mpr hx
  refine ⟨S, hopen.mem_nhds ⟨by dsimp; linarith, lt_add_one _⟩, ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict hopen.measurableSet]
  exact integrableOn_mul_annulus_of_kernel_budget
    (hopen.measurableSet.inter isOpen_quadrant.measurableSet)
    inter_subset_right (half_pos hp) (fun y hy ↦ ⟨hy.1.1.le, hy.1.2.le⟩)
    ((hf.mul (p.measurable_kernel i).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono_set _ inter_subset_right)) hfin hb

/-- The finite-rank term in Part II (4.50) equals the mode integral on the full measurable
elliptic-weighted class. Only the finite kernel budgets enter; finite energy and oddness do not. -/
theorem integralApproximation_apply_of_elliptic (p : VelocityModeParameters) {f : ℝ^2 → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict quadrant))
    (hfin : weightedNorm f ellipticWeight < ⊤)
    {c : Fin p.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    (component : VelocityComponent) (x : ℝ^2) : p.integralApproximation.approx f component x =
      ∫ y in quadrant, f y * ∑ i, p.kernel i y * p.mode i component x :=
  p.integralApproximation_apply (fun i ↦ p.integrableOn_mul_kernel_of_elliptic i hf hfin (hb i)) _ _

end Boussinesq.BoundaryBlowup.VelocityModeParameters
