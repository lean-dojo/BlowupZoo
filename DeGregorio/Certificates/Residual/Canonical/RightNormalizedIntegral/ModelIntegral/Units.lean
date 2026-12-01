/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.ModelQuadrature
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Integer units for the normalized model integral

Each rational panel bound is rounded upward once, in units of `10⁻²⁴`.
The numerical certificate adds only these natural numbers. Indices beyond
the 3,999 ordinary right panels contribute zero, allowing equal-sized blocks.
-/

@[expose] public section

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- The upward-rounded model bound, with zero padding beyond the ordinary panels. -/
def modelIntegralUnits (j : ℕ) : ℕ :=
  if hj : j < 3999 then
    ⌈modelIntegralBound ⟨4000 + j, by omega⟩ * (10 : ℚ) ^ 24⌉₊
  else 0

/-- Upward rounding bounds each rational panel enclosure. -/
theorem modelIntegralBound_le_units (j : Fin 3999) :
    (modelIntegralBound ((Fin.natAdd 4000 j).castAdd 1) : ℝ) ≤
      (modelIntegralUnits j.val : ℝ) / 10 ^ 24 := by
  have h :
      modelIntegralBound ((Fin.natAdd 4000 j).castAdd 1) * (10 : ℚ) ^ 24 ≤
        (modelIntegralUnits j.val : ℚ) := by
    simp only [modelIntegralUnits, dite_eq_left j.isLt]
    exact Nat.le_ceil _
  have hr :
      (modelIntegralBound ((Fin.natAdd 4000 j).castAdd 1) : ℝ) * 10 ^ 24 ≤
        (modelIntegralUnits j.val : ℝ) := by exact_mod_cast h
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 24)).mpr hr


end DeGregorio.Certificates.Residual.RightNormalizedIntegral
