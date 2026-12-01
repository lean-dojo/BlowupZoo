/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.ProfileFactors.Pairs
public meta import DeGregorio.Certificates.ProfileFactors.Pairs
public import CAS.Numerics.Tactic

/-!
# Certified controls for both weight factors

`factorPanelPairCheck` decides `FactorPanelCheck` with natural-number arithmetic
(`factorPanelCheck_of_pair`). CEGA checks all four Bernstein controls on every active panel of
both factors, in ranges of 2400 panels.
-/

@[expose] public section

namespace DeGregorio.Profiles.FactorCertificate

open CAS.Numerics

/-- `FactorPanelCheck q center first last i` as natural comparisons. -/
def factorPanelPairCheck (q center first last i : ℕ) : Bool :=
  natAll 4 (fun k ↦ pairLe (factorUpperPair q center i k) (pairOfNat 0)) &&
    (Nat.ble i first || pairLt (factorUpperPair q center i 0) (pairOfNat 0)) &&
    (Nat.ble last (i + 1) || pairLt (factorUpperPair q center i 3) (pairOfNat 0))

private theorem factorPanelCheck_of_pair (q center first last : ℕ) {i : ℕ} (hi : i < 8000)
    (h : factorPanelPairCheck q center first last i = true) :
    FactorPanelCheck q center first last i := by
  simp only [factorPanelPairCheck, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hall, hfirst⟩, hlast⟩ := h
  have h0 := pairValue_factorUpperPair q center hi 0
  have h3 := pairValue_factorUpperPair q center hi 3
  change pairValue (factorUpperPair q center i 0) = _ at h0
  change pairValue (factorUpperPair q center i 3) = _ at h3
  refine ⟨fun k ↦ ?_, fun hf ↦ ?_, fun hl ↦ ?_⟩
  · have hk := (pairLe_iff _ _).mp (natAll_spec hall k.isLt)
    rwa [pairValue_factorUpperPair q center hi, pairValue_pairOfNat, Nat.cast_zero] at hk
  · rcases hfirst with hf' | hf'
    · omega
    · have hk := (pairLt_iff _ _).mp hf'
      rwa [h0, pairValue_pairOfNat, Nat.cast_zero] at hk
  · rcases hlast with hl' | hl'
    · omega
    · have hk := (pairLt_iff _ _).mp hl'
      rwa [h3, pairValue_pairOfNat, Nat.cast_zero] at hk

private theorem origin_checked_0 :
    natAll 2400 (fun k ↦ factorPanelPairCheck 5 0 0 4800 (0 + k)) = true := by
  cega [fast]

private theorem origin_checked_1 :
    natAll 2400 (fun k ↦ factorPanelPairCheck 5 0 0 4800 (2400 + k)) = true := by
  cega [fast]

private theorem right_checked_0 :
    natAll 2400 (fun k ↦ factorPanelPairCheck 3 8000 3200 8000 (3200 + k)) = true := by
  cega [fast]

private theorem right_checked_1 :
    natAll 2400 (fun k ↦ factorPanelPairCheck 3 8000 3200 8000 (5600 + k)) = true := by
  cega [fast]

/-- Every active origin-factor panel passes the exact finite check. -/
theorem all_origin_factor_panels (i : Fin 8000)
    (_hlo : 0 ≤ i.val) (hhi : i.val < 4800) :
    FactorPanelCheck 5 0 0 4800 i.val := by
  apply factorPanelCheck_of_pair 5 0 0 4800 i.isLt
  rcases (by omega : i.val < 2400 ∨ 2400 ≤ i.val) with h | h
  · exact natAll_range_spec origin_checked_0 (by omega) (by omega)
  · exact natAll_range_spec origin_checked_1 h (by omega)

/-- Every active right-factor panel passes the exact finite check. -/
theorem all_right_factor_panels (i : Fin 8000)
    (hlo : 3200 ≤ i.val) (_hhi : i.val < 8000) :
    FactorPanelCheck 3 8000 3200 8000 i.val := by
  apply factorPanelCheck_of_pair 3 8000 3200 8000 i.isLt
  rcases (by omega : i.val < 5600 ∨ 5600 ≤ i.val) with h | h
  · exact natAll_range_spec right_checked_0 hlo (by omega)
  · exact natAll_range_spec right_checked_1 h (by omega)

end DeGregorio.Profiles.FactorCertificate
