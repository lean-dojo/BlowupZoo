/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.PanelArithmetic
public import CAS.Continuum.Interval.Rational.Bounds
public import CAS.Continuum.Interval.Rational.FiniteSum

/-!
# Independent blocks of candidate panel enclosures

The complete 8000-panel sum is partitioned into 80 blocks of 100 panels.
This changes only the order of exact rational addition. Each block can be replayed
separately, and the checked endpoints can then be combined without reducing the
entire logarithm calculation in one proof.
-/

@[expose] public section

open CAS.Continuum
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The original odd interval is exactly the sum of its independent blocks. -/
theorem candidateOddLogInterval_eq_blocks (bits terms k : ℕ) (x : ℚ) :
    candidateOddLogInterval bits terms k x =
      sum Finset.univ (candidateLogBlock bits terms k true x) := by
  unfold candidateOddLogInterval candidateLogBlock
  exact sum_fin_mul (m := 80) (n := 100) _

/-- The original even interval is exactly the sum of its independent blocks. -/
theorem candidateEvenLogInterval_eq_blocks (bits terms k : ℕ) (x : ℚ) :
    candidateEvenLogInterval bits terms k x =
      sum Finset.univ (candidateLogBlock bits terms k false x) := by
  unfold candidateEvenLogInterval candidateLogBlock
  exact sum_fin_mul (m := 80) (n := 100) _

end DeGregorio.Certificates.Residual
