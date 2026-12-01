/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Checks0
public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Checks1
public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import CAS.Continuum.FinCases
public import DeGregorio.Certificates.Residual.Enclosures.Blocks
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.Residual.Enclosures.Blocks
public meta import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public meta import CAS.Continuum.FinCases
public meta import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Data
public import DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right.Data

/-!
# Certified sum of endpoint derivative panels at 10

The modules `Right.Checks0` and `Right.Checks1` check the eighty blocks with grid balls, and the
stored block endpoints add up to the stored numerator bounds.
-/

@[expose] public section

open CAS.Continuum RationalInterval
open DeGregorio.Certificates.Residual

namespace DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right

/-- All eighty FloatLib block ranges lie within their stored bounds. -/
private theorem blocks_bounds (b : Fin 80) :
    (blockEndpoints b).1 ≤ (candidateLogBlock 50 20 1 false 10 b).lo ∧
      (candidateLogBlock 50 20 1 false 10 b).hi ≤ (blockEndpoints b).2 := by
  refine checkBounds_sound (checkBounds_of_blockCheck b ?_)
  have hb := b.isLt
  by_cases h0 : b.val < 40
  · exact blockCheck_range_0 (by omega) h0
  exact blockCheck_range_1 (by omega) hb

/-- Outward enclosure of the complete reflected derivative numerator. -/
def numerator : RationalInterval where
  lo := (-2158970426351769 / 562949953421312 : ℚ)
  hi := (-4310726748779521 / 1125899906842624 : ℚ)
  hle := by cega [fast]

/-- The stored numerator contains every value of the FloatLib panel sum. -/
theorem numerator_mem {x : ℝ}
    (hx : (candidateEvenLogInterval 50 20 1 10).MemReal x) :
    numerator.MemReal x := by
  rw [candidateEvenLogInterval_eq_blocks] at hx
  apply sum_memReal_of_bounds (candidateLogBlock 50 20 1 false 10)
    blockEndpoints numerator blocks_bounds (by cega [fast]) hx

end DeGregorio.Stability.Nonlocal.Canonical.EndpointReserve.Right
end
