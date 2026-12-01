/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramMomentData
public import CAS.Continuum.Interval.Rational.Matrix
public import CAS.CEGA
public meta import DeGregorio.Stability.Refined.Canonical.GramMomentData
public meta import CAS.Continuum.Interval.Rational.Matrix

/-!
# Signed fourth-trace arithmetic for the refined correction

The pairing swaps the two rows in each of the three numerator pairs. The
matrix itself need not be symmetric. Interval multiplication retains signed
entries through the square, and the trace is computed as the sum of opposite
entry products of that square.

## References

* J. Chen, T. Y. Hou and D. Huang, *On the finite time blowup of the De Gregorio model for the 3D
  Euler equations*, Comm. Pure Appl. Math. 74 (2021), no. 6, 1282–1350,
  [doi:10.1002/cpa.21991](https://doi.org/10.1002/cpa.21991);
  [arXiv:1905.06387v3](https://arxiv.org/abs/1905.06387v3).
  Supplementary material, Section 8.1, the matrix `X = Θ₂ᵀ Θ₁`, whose pairing swaps `θ_{2i-1}` and
  `θ_{2i}`, and the bound (8.27) with `p = 4`.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Continuum RationalInterval
open CAS.Analysis

/-- The six signed Gram-entry intervals with rows permuted by the moment pairing. -/
def gramPairedRange (i j : Fin 3 × Bool) : RationalInterval :=
  gramMomentRange (momentPairSwap i) j

/-- The interval sum for the fourth trace, including every signed mixed term. -/
def gramFourthTraceRange : RationalInterval :=
  matrixTraceFourth gramPairedRange

/-- The compact signed-entry intervals give a fourth-trace upper endpoint below `9.8`. -/
private theorem gramFourthTraceRange_hi_lt : gramFourthTraceRange.hi < 49 / 5 := by
  cega [fast]

/-- Entrywise enclosures imply the signed fourth-trace enclosure. -/
private theorem gramFourthTraceRange_mem
    {M : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℝ}
    (hM : ∀ i j, (gramPairedRange i j).MemReal (M i j)) :
    gramFourthTraceRange.MemReal (Matrix.trace (M ^ 4)) :=
  matrixTraceFourth_sound hM

/-- Any real matrix in the certified paired entry intervals has fourth trace below `9.8`. -/
theorem trace_four_lt_of_gramPairedRange
    {M : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℝ}
    (hM : ∀ i j, (gramPairedRange i j).MemReal (M i j)) :
    Matrix.trace (M ^ 4) < (49 / 5 : ℝ) := by
  have h : (gramFourthTraceRange.hi : ℝ) < ((49 / 5 : ℚ) : ℝ) :=
    Rat.cast_lt.mpr gramFourthTraceRange_hi_lt
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact (gramFourthTraceRange_mem hM).2.trans_lt h

end DeGregorio.Stability.Refined.Canonical
