module

public import BoussinesqBlowup.Boundary.Interfaces.VelocityModes
import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarHessianRepresentation

/-!
# Measurability of the prescribed velocity kernels

## Motivation
Are the far cutoffs and the shifted boundary kernels measurable at cell interfaces?

## The idea
Each cut is an inequality of continuous coordinates. Taking differences, reflecting and
forming finite cases preserve measurability, including at thresholds and poles.

## Main results
* `measurable_truncatedStrainKernel` (all): measurability for any real threshold.
* `VelocityModeParameters.measurable_kernel` (all): measurability of each prescribed kernel.

## Relations
Used by `integralApproximation_functional_of_energy` and
`integrableOn_mul_sub_truncatedStrainKernel`.

## What stays open
Measurability alone gives no integrability near a singular point or at infinity.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Truncating the origin strain outside a closed square gives a measurable quadrant kernel. -/
@[fun_prop] theorem measurable_truncatedStrainKernel (r : ℝ) :
    Measurable (truncatedStrainKernel r) := by
  have proj (j : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  unfold truncatedStrainKernel
  apply Measurable.ite (measurableSet_le measurable_const ((proj 0).max (proj 1))) _
    measurable_const
  unfold strainKernel
  fun_prop

/-- Each raw component kernel, with totalized values at the pole, is measurable. -/
@[fun_prop] theorem measurable_velocityKernel (f : VelocityComponent) :
    Measurable (velocityKernel f) := by
  cases f <;> change Measurable (fun s ↦ velocityKernel _ s) <;>
      simp only [velocityKernel] <;> first
      | exact (PotentialTheory.Planar.measurable_gradientKernel _).neg
      | exact PotentialTheory.Planar.measurable_gradientKernel _
      | exact ((PotentialTheory.Planar.measurable_hessianKernel _ _).div_const _).neg
      | exact (PotentialTheory.Planar.measurable_hessianKernel _ _).div_const _

/-- Measurability of the corrected four-image kernel, including at zero width. -/
theorem measurable_nonsingularKernel (component : VelocityComponent) (a t : ℝ) :
    Measurable (nonsingularKernel component a t) := by
  have proj (j : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have kt (f : VelocityComponent) (t : ℝ) : Measurable (truncatedVelocityKernel f t) :=
    Measurable.ite (measurableSet_le measurable_const ((continuous_abs.measurable.comp (proj 0)).max
      (continuous_abs.measurable.comp (proj 1)))) (measurable_velocityKernel f) measurable_const
  have refl (j : Fin 2) := (PDE.Common.contDiff_coordinateReflection j 0).continuous.measurable
  unfold nonsingularKernel GreenFunction.symmetrizedKernel
  fun_prop (disch := assumption)

namespace VelocityModeParameters

variable (p : VelocityModeParameters)

/-- The quadrant kernels from the mode parameters are measurable, including at the cutoffs. -/
theorem measurable_kernel (i : Fin p.rank) : Measurable (p.kernel i) := by
  have origin : Measurable originKernel := by
    unfold originKernel GreenFunction.quarticKernel
    fun_prop
  have level (f : VelocityComponent) {n : ℕ} (xs : Fin (n + 2) → ℝ) (ts : Fin n → ℝ)
      (k : Fin (n + 2)) : Measurable (boundaryLevelKernel f xs ts k) := by
    unfold boundaryLevelKernel
    cases k using Fin.cases with
    | zero => exact origin
    | succ k =>
      rw [Fin.cases_succ]
      cases k using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact measurable_zero
      | cast m =>
        simpa only [Fin.lastCases_castSucc] using (measurable_nonsingularKernel f _ _).div_const _
  have combine {m n : ℕ} {a : Fin m → ℝ^2 → ℝ} {b : Fin n → ℝ^2 → ℝ}
      (ha : ∀ j, Measurable (a j)) (hb : ∀ j, Measurable (b j)) (k : Fin (m + n)) :
      Measurable (Fin.addCases (motive := fun _ ↦ ℝ^2 → ℝ) a b k) := by
    cases k using Fin.addCases <;> simp [ha, hb]
  exact combine (a := p.farKernel) (fun _ ↦
    (measurable_truncatedStrainKernel _).sub (measurable_truncatedStrainKernel _))
    (combine (fun _ ↦ origin) (combine (a := p.uxKernel) (b := p.uKernel)
      (fun j ↦ (level .ux _ _ j.castSucc).sub (level .ux _ _ j.succ))
      (fun j ↦ (level .u _ _ j.castSucc).sub (level .u _ _ j.succ)))) i

end VelocityModeParameters

end Boussinesq.BoundaryBlowup
