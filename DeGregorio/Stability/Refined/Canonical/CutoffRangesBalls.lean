/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CutoffRanges
public import CAS.Numerics.IntervalBalls
public import CAS.Numerics.Binary64

/-!
# Balls for the shared cutoff enclosure

The cutoff node boxes have endpoints `m / 10000` and `(m + 1) / 10000` for the stored naturals
`m = cutoffLowerInteger i`, read here from one literal in slots of 16 bits
(`cutoffLowerNat_eq`). Their balls are balls of natural fractions (`cutoffNodeBalls`), and the
panel enclosure `cutoffPanelRange` is mirrored by the same case distinction
(`cutoffPanelBalls_encloses`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum

/-- The integers `cutoffLowerInteger`, in slots of 16 bits, the first lowest. -/
def cutoffLowerSlots : ℕ :=
  57694071473293857627225103055126480186482106049447233172460087923018631532490966986336016

/-- The stored integer `cutoffLowerInteger n`, read from its slot. -/
def cutoffLowerNat (n : ℕ) : ℕ := slot 16 n cutoffLowerSlots

private theorem cutoffLowerNat_eq : ∀ m : Fin 21, cutoffLowerNat m.val = cutoffLowerInteger m := by
  decide

/-- The balls of the node box `cutoffNodeBox ⟨n, _⟩` at precision `P`. -/
def cutoffNodeBalls (P n : ℕ) : IntervalBalls :=
  ofFracs P false (cutoffLowerNat n) 10000 false (Nat.add (cutoffLowerNat n) 1) 10000

/-- The balls of `cutoffPanelRange i` at precision `P`. -/
def cutoffPanelBalls (P i : ℕ) : IntervalBalls :=
  cond (Nat.blt i 3200) (const P 1)
    (cond (Nat.blt i 4800)
      ((cutoffNodeBalls P (Nat.add (Nat.div (Nat.sub i 3200) 80) 1)).hull
        (cutoffNodeBalls P (Nat.div (Nat.sub i 3200) 80)))
      (const P 0))

private theorem cutoffNodeBalls_encloses (P : ℕ) (m : Fin 21) :
    (cutoffNodeBalls P m.val).Encloses P (cutoffNodeBox m) :=
  ofFracs_encloses
    (by simp only [cutoffNodeBox, cutoffLowerNat_eq, signedFrac_false, Nat.cast_ofNat])
    (by simp only [cutoffNodeBox, cutoffLowerNat_eq, signedFrac_false, Nat.cast_ofNat,
          Nat.add_eq, Nat.cast_add, Nat.cast_one]
        ring)

/-- `cutoffPanelBalls P i` encloses `cutoffPanelRange i`. -/
theorem cutoffPanelBalls_encloses (P i : ℕ) :
    (cutoffPanelBalls P i).Encloses P (cutoffPanelRange i) := by
  unfold cutoffPanelBalls cutoffPanelRange
  by_cases h₁ : i < 3200
  · rw [show Nat.blt i 3200 = true from Nat.blt_eq.mpr h₁, Bool.cond_true, ite_eq_left h₁]
    exact const_encloses 1
  · rw [show Nat.blt i 3200 = false from Bool.eq_false_iff.mpr fun e ↦ h₁ (Nat.blt_eq.mp e),
      Bool.cond_false, ite_eq_right h₁]
    by_cases h₂ : i < 4800
    · rw [show Nat.blt i 4800 = true from Nat.blt_eq.mpr h₂, Bool.cond_true, dite_eq_left h₂]
      exact hull_encloses
        (cutoffNodeBalls_encloses P ⟨(i - 3200) / 80 + 1, by omega⟩)
        (cutoffNodeBalls_encloses P ⟨(i - 3200) / 80, by omega⟩)
    · rw [show Nat.blt i 4800 = false from Bool.eq_false_iff.mpr fun e ↦ h₂ (Nat.blt_eq.mp e),
        Bool.cond_false, dite_eq_right h₂]
      exact const_encloses 0

end DeGregorio.Stability.Refined.Canonical
