/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.Log

/-!
# Absolute enclosures of the candidate velocity and its first two derivatives

All sums use the rational Hermite candidate itself. Their membership proofs refer
to the real-line Hilbert velocity, with principal values and singular log panels
resolved by the finite panel identities. The curvature includes the outer slope jump.
-/

@[expose] public section

open PDE.Analysis CAS.Continuum
open CAS.Analysis
open RationalInterval

open DeGregorio.Profiles

namespace DeGregorio.Certificates.Residual

/-- The lower endpoint of the certified π interval is positive. -/
theorem piInterval_lo_pos : 0 < piInterval.lo := by
  norm_num [piInterval, piLower]

/-- The odd interval sum contains the exact reflected jet-log sum. -/
theorem candidateOddLogInterval_sound (bits terms k : ℕ) (x : ℚ) :
    (candidateOddLogInterval bits terms k x).MemReal
      (∑ i : Fin 8000,
        (polynomialLogPanel (Polynomial.derivative^[k]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (Polynomial.derivative^[k]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) := by
  apply sum_sound
  intro i _
  simpa only [Rat.cast_neg] using sub_sound
    (candidatePanelInterval_sound bits terms k i x)
    (candidatePanelInterval_sound bits terms k i (-x))

/-- The even interval sum contains the exact reflected jet-log sum. -/
theorem candidateEvenLogInterval_sound (bits terms k : ℕ) (x : ℚ) :
    (candidateEvenLogInterval bits terms k x).MemReal
      (∑ i : Fin 8000,
        (polynomialLogPanel (Polynomial.derivative^[k]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
        polynomialLogPanel (Polynomial.derivative^[k]
            (profilePanel GlobalReplay.candidateSlopes i))
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) := by
  apply sum_sound
  intro i _
  simpa only [Rat.cast_neg] using add_sound
    (candidatePanelInterval_sound bits terms k i x)
    (candidatePanelInterval_sound bits terms k i (-x))

end DeGregorio.Certificates.Residual
