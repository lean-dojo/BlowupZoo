/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Ten.Checks0
public import DeGregorio.Certificates.Residual.Ten.Checks1
public import DeGregorio.Certificates.Residual.Ten.Checks2
public import DeGregorio.Certificates.Residual.Ten.Checks3
public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import CAS.Continuum.FinCases
public import CAS.Numerics.Tactic
public import CAS.Continuum.Interval.Rational.FiniteSum
public import DeGregorio.Certificates.Residual.Enclosures.Blocks
public meta import DeGregorio.Certificates.Residual.Enclosures.Blocks
public meta import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public meta import CAS.Continuum.FinCases
public meta import DeGregorio.Certificates.Residual.Ten.Data
public import DeGregorio.Certificates.Residual.Ten.Data

/-! # Complete checked candidate log sum for Ten

The modules `Ten.Checks0` to `Ten.Checks3` check the eighty blocks with grid balls, and the
stored block endpoints add up to the stored numerator bounds.
-/

@[expose] public section

open CAS.Continuum
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- All eighty FloatLib block enclosures lie within their stored bounds. -/
private theorem candidateTen_blocks (b : Fin 80) :
    (candidateTenBlockEndpoints b).1 ≤
      (candidateLogBlock 100 48 0 true (10 / 1 : ℚ) b).lo ∧
      (candidateLogBlock 100 48 0 true (10 / 1 : ℚ) b).hi ≤
        (candidateTenBlockEndpoints b).2 := by
  refine checkBounds_sound (candidateTen_checkBounds b ?_)
  have hb := b.isLt
  by_cases h0 : b.val < 20
  · exact candidateTenBlockCheck_range_0 (by omega) h0
  by_cases h1 : b.val < 40
  · exact candidateTenBlockCheck_range_1 (by omega) h1
  by_cases h2 : b.val < 60
  · exact candidateTenBlockCheck_range_2 (by omega) h2
  exact candidateTenBlockCheck_range_3 (by omega) hb

/-- Exact outward-rounded enclosure of the complete reflected logarithm sum. -/
def candidateTenNumeratorInterval : RationalInterval where
  lo := (13921364308731198234586552349231 / 633825300114114700748351602688 : ℚ)
  hi := (13921364308731198981364614492699 / 633825300114114700748351602688 : ℚ)
  hle := by cega [fast]

/-- The stored numerator bounds contain every value of the FloatLib sum. -/
theorem candidateTen_numerator_mem {x : ℝ}
    (hx : (candidateOddLogInterval 100 48 0
      (10 / 1 : ℚ)).MemReal x) :
    candidateTenNumeratorInterval.MemReal x := by
  rw [candidateOddLogInterval_eq_blocks] at hx
  apply sum_memReal_of_bounds
    (candidateLogBlock 100 48 0 true (10 / 1 : ℚ))
    candidateTenBlockEndpoints candidateTenNumeratorInterval candidateTen_blocks
    (by cega [fast]) hx

end DeGregorio.Certificates.Residual
end
