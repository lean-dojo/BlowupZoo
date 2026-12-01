/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.TableSoundness

/-!
# Reusing the centered source products for differentiated jets

Differentiating the cubic changes only its four coefficient columns. The nine
products needed for jets zero through two therefore reuse the same integer
source tables; no differentiated spline data are fitted or rounded.
-/

@[expose] public section

open Polynomial CAS.Splines DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- Differentiation shifts the cubic coefficient columns by their exact degrees. -/
theorem candidateCenteredCoefficients_one (i : Fin 8000) :
    candidateCenteredCoefficients 1 i =
      ![candidateCenteredCoefficients 0 i 1, 2 * candidateCenteredCoefficients 0 i 2,
        3 * candidateCenteredCoefficients 0 i 3, 0] := by
  have h (v : Fin 4 → ℚ) :
      differentiateCubicCoefficients v = ![v 1, 2 * v 2, 3 * v 3, 0] := by
    funext r
    fin_cases r <;> simp [differentiateCubicCoefficients]
  simpa only [candidateCenteredCoefficients, Function.iterate_one,
    Function.iterate_zero_apply] using
    h (candidatePanelCoefficients i (referenceMidpointQ i))

/-- The second jet uses just the quadratic and cubic source columns. -/
theorem candidateCenteredCoefficients_two (i : Fin 8000) :
    candidateCenteredCoefficients 2 i =
      ![2 * candidateCenteredCoefficients 0 i 2, 6 * candidateCenteredCoefficients 0 i 3,
        0, 0] := by
  have h (v : Fin 4 → ℚ) :
      (differentiateCubicCoefficients^[2] v) = ![2 * v 2, 6 * v 3, 0, 0] := by
    funext r
    fin_cases r <;>
      simp [Function.iterate_succ_apply', differentiateCubicCoefficients]
    ring
  simpa only [candidateCenteredCoefficients, Function.iterate_zero_apply] using
    h (candidatePanelCoefficients i (referenceMidpointQ i))

end DeGregorio.Stability.Nonlocal.Canonical.Convolution
