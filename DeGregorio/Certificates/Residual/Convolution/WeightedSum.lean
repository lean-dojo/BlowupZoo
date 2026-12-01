/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.MidpointCheck
public import Mathlib.Algebra.Order.Floor.Semiring

public import CAS.Numerics.Sums

/-!
# Reweighting a checked residual square table

One convolution replay supplies upper bounds on all midpoint squares. Rational
weights can then be applied to the stored integers, rounding each product upward
once. The balanced sum checks only integer and rational arithmetic; it never
reevaluates a velocity or a logarithm.
-/

@[expose] public section

open CAS.Numerics

namespace DeGregorio.Certificates.Residual

namespace Convolution

/-- Upward rounding of a rational weight times an integer square bound. -/
def weightedSquare (w : ℕ → ℚ) (i upper : ℕ) : ℕ := ⌈w i * upper⌉₊

/-- The IF1 weight, restricted to the 4000 left midpoint cells. -/
def leftMidpointWeight (i : ℕ) : ℚ :=
  if i < 4000 then (1600 / (2 * i + 1)) ^ 4 else 0

/-- Every left weight is nonnegative. -/
theorem leftMidpointWeight_nonneg (i : ℕ) : 0 ≤ leftMidpointWeight i := by
  unfold leftMidpointWeight
  split_ifs <;> positivity

end Convolution

end DeGregorio.Certificates.Residual
