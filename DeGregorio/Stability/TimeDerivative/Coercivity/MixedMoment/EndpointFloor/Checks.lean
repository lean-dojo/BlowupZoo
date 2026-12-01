/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor.Predicates
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor.Predicates

/-!
# Certified affine lower controls near the endpoint

The shifted finite family covers exactly the 3200 panels from six to ten.
Each comparison includes all four Bernstein controls and the slope uncertainty.
`panelPairCheck` decides `Panel` with natural-number arithmetic (`panel_of_pair`).
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor

open Profiles.TimeMargin Profiles.GlobalReplay CAS.Numerics

/-- `Panel i` as natural comparisons. -/
def panelPairCheck (i : ℕ) : Bool :=
  natAll 4 fun k ↦
    pairLe (pairNeg (pairSmul (3 * slopeNumerator i * denominator)
        (pairSub (pairOfNat 24000) (pairOfNat (3 * i + k)))))
      (pairSmul 100 (factorLowerPair 3 8000 i k))

private theorem panel_of_pair {i : ℕ} (hi : i < 8000) (h : panelPairCheck i = true) : Panel i := by
  intro k
  have hk := (pairLe_iff _ _).mp (natAll_spec h k.isLt)
  have he : pairValue (pairNeg (pairSmul (3 * slopeNumerator i * denominator)
      (pairSub (pairOfNat 24000) (pairOfNat (3 * i + k.val))))) =
      -3 * (slopeNumerator i : ℤ) * (24000 - 3 * (i : ℤ) - k.val) * (denominator : ℤ) := by
    simp only [pairValue_pairNeg, pairValue_pairSmul, pairValue_pairSub, pairValue_pairOfNat]
    push_cast
    ring
  rw [he, pairValue_pairSmul, pairValue_factorLowerPair 3 8000 hi] at hk
  exact hk

private theorem panels_checked_0 : natAll 1600 (fun k ↦ panelPairCheck (4800 + k)) = true := by
  cega [fast]

private theorem panels_checked_1 : natAll 1600 (fun k ↦ panelPairCheck (6400 + k)) = true := by
  cega [fast]

/-- Every panel on the right cutoff region has the certified affine lower controls. -/
theorem all_panels (i : Fin 8000) (hi : 4800 ≤ i.val) : Panel i.val := by
  apply panel_of_pair i.isLt
  rcases (by omega : i.val < 6400 ∨ 6400 ≤ i.val) with h | h
  · exact natAll_range_spec panels_checked_0 hi (by omega)
  · exact natAll_range_spec panels_checked_1 h (by omega)

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.EndpointFloor
