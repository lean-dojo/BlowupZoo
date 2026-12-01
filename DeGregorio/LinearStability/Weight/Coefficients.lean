/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.LinearStability.Weight.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import CAS.ExactTactic

/-!
# Derivatives and measurability of the stability coefficients

The derivative weight needs only a nonzero differentiable profile at the
point in question. Totalized coefficient formulas remain measurable at
their singular endpoints and wherever a classical derivative fails to exist.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Section 4.4, the weight `ψ` of (4.37) and the damping coefficient `D₂(ω̄)` of (4.39).
-/

@[expose] public section

noncomputable section

namespace DeGregorio.LinearStability

/-- Differentiate the weight (4.37) away from its denominator zeros. -/
theorem hasDerivAt_derivativeEnergyWeight
    {L x fx : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt f fx x) (hL : L ≠ 0) (hx : x ≠ 0) (hfx : f x ≠ 0) :
    HasDerivAt (derivativeEnergyWeight L f)
      (fx / f x ^ 2 * (1 / x - x / L ^ 2) +
        (f x)⁻¹ * (1 / x ^ 2 + 1 / L ^ 2)) x := by
  have hkernel : HasDerivAt (fun y : ℝ ↦ 1 / y - y / L ^ 2)
      (-(1 / x ^ 2) - 1 / L ^ 2) x := by
    cas
  convert (hf.inv hfx).neg.mul hkernel using 1
  · rfl
  · cas

/-- The derivative damping coefficient is measurable, with totalized
division at zeros of the weight. -/
theorem measurable_derivativeDampingCoefficient
    {c : ℝ} {u psi : ℝ → ℝ} (hu : Measurable u) (hpsi : Measurable psi) :
    Measurable (derivativeDampingCoefficient c u (deriv u) psi (deriv psi)) := by
  have huX := measurable_deriv u
  have hpsiX := measurable_deriv psi
  unfold derivativeDampingCoefficient transportWeightDerivative transportProfile
  fun_prop

/-- The second velocity derivative times the derivative weight is measurable
even at points where the totalized classical derivative vanishes. -/
theorem measurable_velocityCurvature_mul_derivativeEnergyWeight
    {L : ℝ} {u f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ deriv (deriv u) x * derivativeEnergyWeight L f x) :=
  (measurable_deriv (deriv u)).mul (measurable_derivativeEnergyWeight hf)

end DeGregorio.LinearStability
