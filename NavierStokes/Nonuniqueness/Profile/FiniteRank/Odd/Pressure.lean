/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Candidate
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.Pressure
public import NavierStokes.Nonuniqueness.Profile.Eigenpair.RadialTail
public import PDE.Analysis.Calculus.Radial.AngularGradientIntegrability
public import PDE.FDeriv.PartialDeriv
public import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.Fluid.Incompressible.LerayProjection
public import PDE.FDeriv.Operators
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Stored pressure of the odd finite-rank fields

The pressure is stored in the radial sines `sin((2m+2)β)`, the even sine branch of
`Eigenpair.physicalRadialMode`, with the compactification factor `cos β`, and in the odd
angular cosines `cos((2l+1)θ)`, whose Cartesian form is the Chebyshev polynomial `T_{2l+1}` of
the polar cosine. The Cartesian pressure is smooth off the origin, including on the axis, and
vanishes at the origin. Its values have inverse-square and its radial derivatives inverse-cube
tails, so the pressure and its derivative are square integrable; almost every coordinate line
avoids the origin, so the classical partial derivatives are global weak derivatives. The
pressure therefore has an H¹ realization, and the Leray projection annihilates its gradient. The
stored pressure is `-π` for the pressure `π` in the sign of Assumption 1, as
`PressureConvention.lean` records for the profile.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE.Analysis.Radial
open NavierStokes.SpectralProfile.Eigenpair (physicalRadialMode evenSineBranch evenSineMode
  pressureAngularKernel contDiff_pressureAngularKernel pressureAngularKernel_point
  contDiff_physicalRadialMode_infty radialCoefficientBudget radialCoefficientBudget_nonneg
  abs_physicalRadialMode_le_inv_radius_sq abs_deriv_physicalRadialMode_le_inv_radius_cube
  radialEvaluation radialMode_evenSineBranch)
open scoped BigOperators ENNReal Sobolev Topology

namespace OddCoefficients

open PDE

variable {M L : ℕ} (B : OddCoefficients M L)

/-- One radial column of the Cartesian pressure. -/
def cartesianPressureMode (l : Fin L) (x : ℝ^3) : ℝ :=
  physicalRadialMode B.scale evenSineBranch (fun m ↦ B.pressure m l) ‖x‖ *
    pressureAngularKernel l (NormedSpace.normalize x)

/-- The Cartesian stored pressure, `-π` for the pressure `π` in the sign of Assumption 1. -/
def cartesianPressure (x : ℝ^3) : ℝ :=
  ∑ l : Fin L, B.cartesianPressureMode l x

/-- The Cartesian pressure is the physical spherical pressure at every positive radius. -/
theorem cartesianPressure_point {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianPressure (PDE.CoordinateSystems.Spherical.point r θ φ) =
      B.physicalPressure r θ := by
  simp only [cartesianPressure, cartesianPressureMode,
    PDE.CoordinateSystems.Spherical.norm_point hr, pressureAngularKernel_point _ hr,
    physicalPressure, compactifiedPressure, physicalRadialMode, radialEvaluation,
    radialMode_evenSineBranch, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Each pressure column is smooth off the origin, including on the axis. -/
theorem contDiffAt_cartesianPressureMode (l : Fin L) {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (B.cartesianPressureMode l) x := by
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (NormedSpace.normalize : ℝ^3 → ℝ^3) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact ((contDiff_physicalRadialMode_infty B.scale evenSineBranch
    (fun m ↦ B.pressure m l)).contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
    ((contDiff_pressureAngularKernel l).contDiffAt.comp x hn)

/-- The pressure is smooth away from the origin, including on the symmetry axis. -/
theorem contDiffAt_cartesianPressure {x : ℝ^3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) B.cartesianPressure x := by
  apply ContDiffAt.sum
  intro l _
  exact B.contDiffAt_cartesianPressureMode l hx

variable (hscale : 0 < B.scale)
include hscale

/-- Every pressure column has finite whole-space energy. -/
theorem memLp_two_cartesianPressureMode (l : Fin L) :
    MemLp (B.cartesianPressureMode l) 2 volume := by
  apply memLp_two_radial_mul_normalize
    (contDiff_physicalRadialMode_infty B.scale evenSineBranch (fun m ↦ B.pressure m l)).continuous
    (contDiff_pressureAngularKernel l).continuous
  refine ⟨B.scale ^ 2 * radialCoefficientBudget (fun m ↦ B.pressure m l) 1,
    mul_nonneg (sq_nonneg _) (radialCoefficientBudget_nonneg _ _), fun r hr ↦ ?_⟩
  exact abs_physicalRadialMode_le_inv_radius_sq hscale (by linarith) evenSineBranch _

/-- Every pressure column has a square-integrable Cartesian derivative. -/
theorem memLp_two_fderiv_cartesianPressureMode (l : Fin L) :
    MemLp (fderiv ℝ (B.cartesianPressureMode l)) 2 volume := by
  apply memLp_two_fderiv_radial_mul_normalize
    ((contDiff_physicalRadialMode_infty B.scale evenSineBranch
      (fun m ↦ B.pressure m l)).of_le (by simp))
    ((contDiff_pressureAngularKernel l).of_le (by simp))
  have hbudget := radialCoefficientBudget_nonneg (fun m ↦ B.pressure m l) 1
  refine ⟨B.scale ^ 2 * radialCoefficientBudget (fun m ↦ B.pressure m l) 1,
    by positivity, 2 * B.scale ^ 2 * radialCoefficientBudget (fun m ↦ B.pressure m l) 1,
    by positivity, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact abs_physicalRadialMode_le_inv_radius_sq hscale (by linarith) evenSineBranch _
  · exact abs_deriv_physicalRadialMode_le_inv_radius_cube hscale (by linarith) evenSineBranch _

/-- The pressure has finite whole-space energy. -/
theorem memLp_two_cartesianPressure : MemLp B.cartesianPressure 2 volume :=
  memLp_finsetSum Finset.univ fun l _ ↦ B.memLp_two_cartesianPressureMode hscale l

/-- The pressure derivative has finite whole-space energy. -/
theorem memLp_two_fderiv_cartesianPressure : MemLp (fderiv ℝ B.cartesianPressure) 2 volume := by
  let : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ) := inferInstance
  let : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ) := inferInstance
  have hsum := memLp_finsetSum Finset.univ fun l _ ↦
    B.memLp_two_fderiv_cartesianPressureMode hscale l
  apply MemLp.ae_eq ?_ hsum
  filter_upwards [volume.ae_ne (0 : ℝ^3)] with x hx
  exact (fderiv_fun_sum (fun l _ ↦
    (B.contDiffAt_cartesianPressureMode l hx).differentiableAt (by simp))).symm

/-- Each pressure partial derivative has finite whole-space energy. -/
theorem memLp_two_partialDeriv_cartesianPressure (i : Fin 3) :
    MemLp (PDE.partialDeriv i B.cartesianPressure) 2 volume :=
  (B.memLp_two_fderiv_cartesianPressure hscale).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))

/-- The classical pressure partial derivative is its global weak derivative. -/
theorem hasWeakDerivativeOn_cartesianPressure (i : Fin 3) :
    HasWeakDerivativeOn Set.univ [i] B.cartesianPressure
      (PDE.partialDeriv i B.cartesianPressure) := by
  apply hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero
    (n := 2) (fun x hx ↦ (B.contDiffAt_cartesianPressure hx).of_le (by simp))
  · exact ((B.memLp_two_cartesianPressure hscale).locallyIntegrable
      (by norm_num)).locallyIntegrableOn Set.univ
  · exact ((B.memLp_two_partialDeriv_cartesianPressure hscale i).locallyIntegrable
      (by norm_num)).locallyIntegrableOn Set.univ

/-- The pressure gradient belongs to the whole-space `L²` pivot. -/
theorem memLp_two_gradient_cartesianPressure :
    MemLp (gradient B.cartesianPressure) 2 (domainMeasure 3 Set.univ) := by
  apply memLp_piLp_iff.mpr
  intro i
  simpa only [gradient_apply_eq_partialDeriv, domainMeasure, Measure.restrict_univ] using
    B.memLp_two_partialDeriv_cartesianPressure hscale i

end OddCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
