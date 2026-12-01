/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.PsiFloor.Pairs
public meta import DeGregorio.Certificates.PsiFloor.Pairs
public import CAS.Numerics.Tactic

/-!
# Checks of the integer margin controls

All 48000 integer margin controls, from natural-number checks over four ranges of panels.
-/

@[expose] public section

namespace DeGregorio.Profiles.PsiFloorCertificate

open CAS.Numerics

private theorem panels_checked_0 : natAll 2000 (fun k ↦ panelPairCheck (0 + k)) = true := by
  cega [fast]

private theorem panels_checked_1 : natAll 2000 (fun k ↦ panelPairCheck (2000 + k)) = true := by
  cega [fast]

private theorem panels_checked_2 : natAll 2000 (fun k ↦ panelPairCheck (4000 + k)) = true := by
  cega [fast]

private theorem panels_checked_3 : natAll 2000 (fun k ↦ panelPairCheck (6000 + k)) = true := by
  cega [fast]

/-- Every one of the 8000 physical panels passes all six exact checks. -/
theorem all_panels (i : Fin 8000) : PanelCheck i.val := by
  apply panelCheck_of_pair i.isLt
  have hi := i.isLt
  rcases (by omega : i.val < 2000 ∨ (2000 ≤ i.val ∧ i.val < 4000) ∨
      (4000 ≤ i.val ∧ i.val < 6000) ∨ 6000 ≤ i.val) with h | h | h | h
  · exact natAll_range_spec panels_checked_0 (by omega) (by omega)
  · exact natAll_range_spec panels_checked_1 h.1 (by omega)
  · exact natAll_range_spec panels_checked_2 h.1 (by omega)
  · exact natAll_range_spec panels_checked_3 h (by omega)

end DeGregorio.Profiles.PsiFloorCertificate
