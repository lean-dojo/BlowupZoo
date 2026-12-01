/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Pairs
public import CAS.Numerics.Tactic
public meta import DeGregorio.Certificates.SlopeResidual.Pairs

/-!
# Integer certificates for interior Hermite slope controls


At every interior node, the candidate slope magnitude plus its certified error
fits below `-2400` times the actual nodal value. This is the integer form of the
cubic control inequality, using the common denominator and residual budget
from the profile data.
The check ranges over interior nodes; `interiorControlPairCheck` decides it with
natural-number arithmetic (`interiorControlCheck_of_pair`).
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open CAS.Numerics

/-- The interior control inequality after multiplication by the common positive denominator. -/
def InteriorControlCheck (i : ℕ) : Prop :=
  |slopeInteger i| + residualBudget ≤ -2400 * valueInteger i

instance (i : ℕ) : Decidable (InteriorControlCheck i) := by
  unfold InteriorControlCheck
  infer_instance

/-- `InteriorControlCheck i` as one natural comparison. -/
def interiorControlPairCheck (i : ℕ) : Bool :=
  pairLe (pairAdd (pairAbsPair (slopePair i)) (pairOfNat residualBudget))
    (pairSmul 2400 (pairNeg (valuePair i)))

private theorem interiorControlCheck_of_pair {i : ℕ} (hi : i < 8001)
    (h : interiorControlPairCheck i = true) : InteriorControlCheck i := by
  have hk := (pairLe_iff _ _).mp h
  simp only [pairValue_pairAdd, pairValue_pairAbsPair, pairValue_pairOfNat, pairValue_pairSmul,
    pairValue_pairNeg, pairValue_slopePair hi, pairValue_valuePair hi, Nat.cast_ofNat] at hk
  unfold InteriorControlCheck
  linarith only [hk]

private theorem interior_checked_0 :
    natAll 4000 (fun k ↦ interiorControlPairCheck (1 + k)) = true := by
  cega [fast]

private theorem interior_checked_1 :
    natAll 3999 (fun k ↦ interiorControlPairCheck (4001 + k)) = true := by
  cega [fast]

private theorem interior_controls_checked :
    ∀ j : Fin 7999, InteriorControlCheck (1 + j.val) := by
  intro j
  have hj := j.isLt
  apply interiorControlCheck_of_pair (by omega)
  rcases (by omega : j.val < 4000 ∨ 4000 ≤ j.val) with h | h
  · exact natAll_range_spec interior_checked_0 (by omega) (by omega)
  · exact natAll_range_spec interior_checked_1 (by omega) (by omega)

/-- Every interior Hermite node satisfies the exact integer control inequality. -/
theorem all_interior_control_checks (i : Fin 8001) (hi : 0 < i.val ∧ i.val < 8000) :
    InteriorControlCheck i.val := by
  have h := interior_controls_checked ⟨i.val - 1, by omega⟩
  simpa only [Nat.add_sub_cancel' (by omega : 1 ≤ i.val)] using h

end DeGregorio.Profiles.GlobalReplay
