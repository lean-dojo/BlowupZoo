/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientIntegrability
public import PDE.FDeriv.Operators
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Whole-space integrability of the candidate's convection term

The exact velocity's global bound and finite derivative energy give an `L²`
convective term. The classical derivative off the origin is the derivative
representative already identified in the Sobolev construction. No small
numerical convection or residual bound is asserted.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Filter
open scoped ENNReal

/-- The actual Cartesian convection term is measurable. -/
theorem CandidateCoefficients.measurable_advectiveDerivative_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) :
    Measurable (PDE.advectiveDerivative B.cartesianVelocity B.cartesianVelocity) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ^3) (F := ℝ^3)).continuous.measurable.comp
    ((measurable_fderiv ℝ B.cartesianVelocity).prodMk B.continuous_cartesianVelocity.measurable)

/-- The exact candidate's full convection term has finite whole-space `L²` norm. -/
theorem CandidateCoefficients.memLp_two_advectiveDerivative_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (PDE.advectiveDerivative B.cartesianVelocity B.cartesianVelocity) 2 volume := by
  obtain ⟨C, _, hbound⟩ := B.exists_bound_cartesianVelocity
  apply (B.memLp_two_fderiv_cartesianVelocity hscale).of_le_mul (c := C)
    B.measurable_advectiveDerivative_cartesianVelocity.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  exact ((fderiv ℝ B.cartesianVelocity x).le_opNorm (B.cartesianVelocity x)).trans
    ((mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_comm _ _))

end NavierStokes.SpectralProfile
