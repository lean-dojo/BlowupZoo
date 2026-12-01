/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.RemainderBounds.Table
public import DeGregorio.Certificates.Residual.Convolution.ResidualVariation
public import DeGregorio.Certificates.Residual.Quadrature.MidpointIntegral
public import DeGregorio.Certificates.ScalarClosure

/-!
# The ordinary canonical residual-square integral

The complete numerical replay controls the candidate residual derivative on
all 8000 open panels. The canonical transfer includes slope and normalization
rounding. Together with the checked midpoint square sum, these controls close
the ordinary residual integral over the whole support.
-/

@[expose] public section

open MeasureTheory Set
open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual.Convolution

/-- The frozen candidate residual has uniformly bounded slope between knots. -/
theorem abs_deriv_candidatePanelResidual_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (candidatePanelResidual i) x| ≤ (1 / 80 : ℝ) :=
  abs_deriv_candidatePanelResidual_le_of_checked RemainderBounds.remainder_checked i hx

/-- The canonical residual satisfies `IF₃ ≤ 2 · 10⁻⁹` on the entire support. -/
theorem integral_canonicalResidual_sq_le :
    (∫ x in (0 : ℝ)..10, canonicalResidual x ^ 2) ≤ residualIntegralUpper :=
  integral_canonicalResidual_sq_le_of_candidate_deriv_bound
    (fun i _ hx ↦ abs_deriv_candidatePanelResidual_le i hx)

end DeGregorio.Certificates.Residual.Convolution
