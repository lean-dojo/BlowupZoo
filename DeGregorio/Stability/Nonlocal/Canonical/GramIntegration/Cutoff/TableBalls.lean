/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Table

/-!
# Balls of the fine cutoff ranges on the paper panels

`nodeBalls P j`, `extendedNodeBalls P j` and `panelRangeBalls P i` enclose `nodeRange`,
`extendedNodeRange` and `panelRange` at precision `P`; the node endpoints are fractions of the
natural slots of `lowerEndpointBlocks` (`panelRangeBalls_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open CAS.Numerics CAS.Continuum RationalInterval

/-- The balls of `nodeRange j` at precision `P`. -/
def nodeBalls (P j : ℕ) : IntervalBalls :=
  IntervalBalls.ofFracs P false (nodeLower j) 1000000000 false (nodeLower j + 3) 1000000000

/-- The balls of `extendedNodeRange j` at precision `P`. -/
def extendedNodeBalls (P j : ℕ) : IntervalBalls :=
  cond (Nat.blt j 40) ((nodeBalls P 0).hull (IntervalBalls.const P 1))
    (cond (Nat.ble j 1560) (nodeBalls P (j - 40))
      ((IntervalBalls.const P 0).hull (nodeBalls P 1520)))

/-- The balls of `panelRange i` at precision `P`. -/
def panelRangeBalls (P i : ℕ) : IntervalBalls :=
  cond (Nat.blt i 3200) (IntervalBalls.const P 1)
    (cond (Nat.blt i 4800)
      ((extendedNodeBalls P (i + 1 - 3200)).hull (extendedNodeBalls P (i - 3200)))
      (IntervalBalls.const P 0))

private theorem nodeBalls_encloses (P : ℕ) (j : Fin 1521) :
    (nodeBalls P j.val).Encloses P (nodeRange j) :=
  IntervalBalls.ofFracs_encloses (by rw [nodeRange_lo]; rfl) (by rw [nodeRange_hi]; rfl)

private theorem extendedNodeBalls_encloses (P j : ℕ) :
    (extendedNodeBalls P j).Encloses P (extendedNodeRange j) := by
  unfold extendedNodeBalls extendedNodeRange
  by_cases h₁ : j < 40
  · rw [show Nat.blt j 40 = true from Nat.blt_eq.mpr h₁, Bool.cond_true, ite_eq_left h₁]
    exact IntervalBalls.hull_encloses (nodeBalls_encloses P 0) (IntervalBalls.const_encloses 1)
  · rw [show Nat.blt j 40 = false from Bool.eq_false_iff.mpr fun e ↦ h₁ (Nat.blt_eq.mp e),
      Bool.cond_false, ite_eq_right h₁]
    by_cases h₂ : j ≤ 1560
    · rw [show Nat.ble j 1560 = true from Nat.ble_eq.mpr h₂, Bool.cond_true, dite_eq_left h₂]
      exact nodeBalls_encloses P ⟨j - 40, by omega⟩
    · rw [show Nat.ble j 1560 = false from Bool.eq_false_iff.mpr fun e ↦ h₂ (Nat.ble_eq.mp e),
        Bool.cond_false, dite_eq_right h₂]
      exact IntervalBalls.hull_encloses (IntervalBalls.const_encloses 0)
        (nodeBalls_encloses P (Fin.last 1520))

/-- `panelRangeBalls P i` encloses `panelRange i`. -/
theorem panelRangeBalls_encloses (P i : ℕ) : (panelRangeBalls P i).Encloses P (panelRange i) := by
  unfold panelRangeBalls panelRange
  by_cases h₁ : i < 3200
  · rw [show Nat.blt i 3200 = true from Nat.blt_eq.mpr h₁, Bool.cond_true, ite_eq_left h₁]
    exact IntervalBalls.const_encloses 1
  · rw [show Nat.blt i 3200 = false from Bool.eq_false_iff.mpr fun e ↦ h₁ (Nat.blt_eq.mp e),
      Bool.cond_false, ite_eq_right h₁]
    by_cases h₂ : i < 4800
    · rw [show Nat.blt i 4800 = true from Nat.blt_eq.mpr h₂, Bool.cond_true, ite_eq_left h₂]
      exact IntervalBalls.hull_encloses (extendedNodeBalls_encloses P _)
        (extendedNodeBalls_encloses P _)
    · rw [show Nat.blt i 4800 = false from Bool.eq_false_iff.mpr fun e ↦ h₂ (Nat.blt_eq.mp e),
        Bool.cond_false, ite_eq_right h₂]
      exact IntervalBalls.const_encloses 0

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
