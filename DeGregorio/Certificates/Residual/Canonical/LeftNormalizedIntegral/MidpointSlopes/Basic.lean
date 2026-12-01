/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.LeftNormalizedIntegral.Derivative
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exact units for the midpoint slope energy

The differentiated quotient is enclosed before squaring, preserving its origin
cancellation. Upward rounding expresses each cell's contribution in integer
units of `10⁻²⁴`. The numerical certificate groups the 800 cells into sixteen
blocks, without changing the midpoint derivatives.
-/

@[expose] public section

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral

/-- An upper bound for one midpoint slope contribution, in units of `10⁻²⁴`. -/
def midpointSlopeUnits (i : Fin 800) : ℕ :=
  ⌈(normalizedResidualDerivInterval (i.castAdd 7200)).absMax ^ 2 / 800 * 10 ^ 24⌉₊

/-- The rounded enclosure bounds the derivative at its midpoint. -/
theorem midpoint_slope_sq_le_units (i : Fin 800) :
    deriv candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 7200)) ^ 2 / 800 ≤
      (midpointSlopeUnits i : ℝ) / 10 ^ 24 := by
  have ha := abs_le_absMax (normalizedResidualDerivInterval_sound (i.castAdd 7200))
  have hs :
      deriv candidateLeftNormalizedResidual (referenceMidpointQ (i.castAdd 7200)) ^ 2 ≤
        ((normalizedResidualDerivInterval (i.castAdd 7200)).absMax : ℝ) ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ha)).2 ha
  have hq : (normalizedResidualDerivInterval (i.castAdd 7200)).absMax ^ 2 / 800 *
      10 ^ 24 ≤ (midpointSlopeUnits i : ℚ) := Nat.le_ceil _
  have hr : ((normalizedResidualDerivInterval (i.castAdd 7200)).absMax : ℝ) ^ 2 /
      800 * 10 ^ 24 ≤ (midpointSlopeUnits i : ℝ) := by exact_mod_cast hq
  exact (div_le_div_of_nonneg_right hs (by norm_num)).trans
    ((le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 24)).mpr hr)

/-- The standard product enumeration partitions the first 800 panels into blocks of fifty. -/
def midpointSlopePanel (b : Fin 16) (i : Fin 50) : Fin 800 :=
  finProdFinEquiv (b, i)

/-- The integer contribution of a fifty-panel block. -/
def midpointSlopeBlock (b : Fin 16) : ℕ :=
  ∑ i : Fin 50, midpointSlopeUnits (midpointSlopePanel b i)

/-- Every panel occurs exactly once in the block sum. -/
theorem midpointSlopeUnits_sum_eq_blocks :
    (∑ i : Fin 800, midpointSlopeUnits i) = ∑ b : Fin 16, midpointSlopeBlock b := by
  exact ((finProdFinEquiv (m := 16) (n := 50)).sum_comp midpointSlopeUnits).symm.trans
    (Fintype.sum_prod_type _)

end DeGregorio.Certificates.Residual.Convolution.LeftNormalizedIntegral
