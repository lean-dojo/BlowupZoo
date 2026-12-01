/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The sine of twice an arctangent

`sin (2 arctan x) = 2 x / (1 + x ^ 2)` (`Real.sin_two_mul_arctan`): the double-angle formula with
`sin (arctan x) = x / √(1 + x ^ 2)` and `cos (arctan x) = 1 / √(1 + x ^ 2)`. It gives the doubled
compactified angles of the rational nodes, at the ball nodes of the odd rows and at the radial
nodes of the gradient certificate.
-/

public section

namespace Real

/-- `sin (2 arctan x) = 2 x / (1 + x ^ 2)`. -/
theorem sin_two_mul_arctan (x : ℝ) : sin (2 * arctan x) = 2 * x / (1 + x ^ 2) := by
  have h1 : (0 : ℝ) ≤ 1 + x ^ 2 := by positivity
  rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, mul_one, ← sq,
    sq_sqrt h1]
  ring

end Real
