/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.Energy
public import DeGregorio.Certificates.Residual.Convolution.LeftDerivativeQuadrature
public import DeGregorio.Certificates.ScalarClosure

/-!
# The canonical left weighted derivative integral

The checked midpoint sum and the continuum derivative energy bound
give the candidate integral. The proved candidate-to-canonical derivative
transfer then gives `IF4 ≤ 3 · 10⁻⁹` (`leftDerivativeIntegralUpper`) for the integral
`IF4 = ∫₀⁵ F'²/x²` of the canonical residual. Chen, Hou and Huang bound the same integral for
their profile by `6.762 · 10⁻⁹`.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 9, the integral `IF4` of (9.13).
-/

@[expose] public noncomputable section

open MeasureTheory

namespace DeGregorio.Certificates.Residual.Convolution

/-- The integral `IF4` of the canonical residual is at most `leftDerivativeIntegralUpper`. -/
theorem integral_canonicalResidualDeriv_leftWeighted_sq_le :
    (∫ x in (0 : ℝ)..5, canonicalResidualDeriv x ^ 2 / x ^ 2) ≤ leftDerivativeIntegralUpper :=
  LeftDerivativeIntegral.integral_canonical_leftWeighted_sq_le_of_derivative_energy
    LeftDerivativeIntegral.memLp_deriv_normalized_residual_derivative
    LeftDerivativeIntegral.sum_integral_normalized_derivative_sq_le

end DeGregorio.Certificates.Residual.Convolution
