/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PressureSobolev
public import PDE.FDeriv.Calculus

/-!
# The pressure of Assumption 1

The pressure `p` of Assumption 1 is `-P` for the stored pressure evaluator `P`: the
source notebook forms the residual `convection - get_linear(U, P)`, and `get_linear`
adds `∇P`. Negation preserves the Sobolev regularity of `P` and the vanishing Leray
projection of its gradient.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace PDE
open scoped Sobolev ENNReal

/-- The pressure `p` of Assumption 1, `-P` for the stored source pressure evaluator `P`. -/
def CandidateCoefficients.cartesianPaperPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) : ℝ := -B.cartesianPressure x

/-- The gradient of the pressure of Assumption 1 is `-∇P`. -/
theorem CandidateCoefficients.gradient_cartesianPaperPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (x : ℝ^3) :
    gradient B.cartesianPaperPressure x = -gradient B.cartesianPressure x := by
  change gradient (-B.cartesianPressure) x = _
  exact gradient_neg B.cartesianPressure x

/-- The gradient of the pressure of Assumption 1 belongs to whole-space `L²`. -/
theorem CandidateCoefficients.memLp_two_gradient_cartesianPaperPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (gradient B.cartesianPaperPressure) 2 (domainMeasure 3 Set.univ) := by
  have heq : gradient B.cartesianPaperPressure = -gradient B.cartesianPressure :=
    funext (B.gradient_cartesianPaperPressure)
  rw [heq]
  exact (B.memLp_two_gradient_cartesianPressure hscale).neg

end NavierStokes.SpectralProfile
