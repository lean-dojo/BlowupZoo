/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ThirdJetBounds
public import DeGregorio.Certificates.SlopeResidual.Pairs
public import CAS.Numerics.Tactic
public meta import DeGregorio.Stability.Refined.Canonical.ThirdJetBounds
public meta import DeGregorio.Certificates.SlopeResidual.Pairs

/-!
# Third-source bounds on the complete interior region

The source panels ending at or before `39/4` satisfy the bound one half.
The last two hundred panels use an integrated source estimate instead.
`thirdJetPairCheck` decides `thirdJetBoundCheck` with natural-number arithmetic
(`thirdJetBoundCheck_of_pair`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open DeGregorio.Profiles.GlobalReplay CAS.Numerics
open DeGregorio.Stability.Nonlocal.Canonical.Convolution

/-- The third source numerator `sourceNumerator 3 i` as a pair. -/
def thirdSourcePair (i : ℕ) : ℕ × ℕ :=
  pairAdd (pairSmul 6553600000000 (pairSub (valuePair i) (valuePair (i + 1))))
    (pairSmul 4096000000 (pairAdd (slopePair i) (slopePair (i + 1))))

private theorem sourceNumerator_three (i : ℕ) : sourceNumerator 3 i =
    6553600000000 * (valueInteger i - valueInteger (i + 1)) +
      4096000000 * (slopeInteger i + slopeInteger (i + 1)) := rfl

private theorem pairValue_thirdSourcePair {i : ℕ} (hi : i < 8000) :
    pairValue (thirdSourcePair i) = sourceNumerator 3 i := by
  rw [sourceNumerator_three]
  simp only [thirdSourcePair, pairValue_pairAdd, pairValue_pairSmul, pairValue_pairSub,
    pairValue_valuePair (by omega : i < 8001), pairValue_valuePair (by omega : i + 1 < 8001),
    pairValue_slopePair (by omega : i < 8001), pairValue_slopePair (by omega : i + 1 < 8001)]
  push_cast
  ring

/-- `thirdJetBoundCheck i` as one natural comparison. -/
def thirdJetPairCheck (i : ℕ) : Bool :=
  pairLe (pairSmul 12 (pairAbsPair (thirdSourcePair i))) (pairOfNat sourceDenominator)

private theorem thirdJetBoundCheck_of_pair {i : ℕ} (hi : i < 8000)
    (h : thirdJetPairCheck i = true) :
    thirdJetBoundCheck i = true := by
  have hk := (pairLe_iff _ _).mp h
  simp only [pairValue_pairSmul, pairValue_pairAbsPair, pairValue_pairOfNat,
    pairValue_thirdSourcePair hi] at hk
  exact decide_eq_true (by exact_mod_cast hk)

private theorem third_jet_checked_0 :
    natAll 3900 (fun k ↦ thirdJetPairCheck (0 + k)) = true := by
  cega [fast]

private theorem third_jet_checked_1 :
    natAll 3900 (fun k ↦ thirdJetPairCheck (3900 + k)) = true := by
  cega [fast]

/-- The candidate third jet is bounded on every source panel ending at or before `39/4`. -/
theorem third_jet_bound_check : ∀ i : Fin 8000, i.val < 7800 →
    thirdJetBoundCheck i.val = true := by
  intro i hi
  apply thirdJetBoundCheck_of_pair i.isLt
  rcases (by omega : i.val < 3900 ∨ 3900 ≤ i.val) with h | h
  · exact natAll_range_spec third_jet_checked_0 (by omega) (by omega)
  · exact natAll_range_spec third_jet_checked_1 h (by omega)

end DeGregorio.Stability.Refined.Canonical
