/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorProgram
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateTableWide
public import CAS.Numerics.RotationIteration
public import CAS.Numerics.TrigTable
public import CAS.Numerics.PackedSpread

/-!
# The intermediate fields at the nodes of the ball rule

At a point of radius `r = 32 u / v` the compactified radius `β = arctan (r / 22)` has the
rational `cos 2β = (121 v² - 256 u²) / D` and `sin 2β = 352 u v / D`, `D = 121 v² + 256 u²`. The
program `ballPRows k u v` computes, on the grid `2^-47`, the coefficients of the angular modes
`Θ_{k,l}` of the frame component `k` of all intermediate fields `j` divided by `(4π)^(-1/2)`,
`(cos² β / sin β) ∑_m C_{j k m l} 2^-30 cos 2mβ`: the modes `2^100 cos 2mβ` of all `m ≤ 300` by the
rounded rotation from `(cos 2β, sin 2β)` (`ballModeRows`), the sums over `m` for all fields and
modes at once by one packed row combination of the wide coefficient rows (`ballFirstStage`,
`IntermediateTableWide`), and the weight `cos² β / sin β = 121 v² / (16 u √D)` from an integer
square root (`ballWeight`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- `D = 121 v² + 256 u²`. -/
def ballNodeDen (u v : ℕ) : ℕ := Nat.add (Nat.mul 121 (Nat.mul v v)) (Nat.mul 256 (Nat.mul u u))

/-- `2^102 + 2^100 cos 2β`, rounded down. -/
def ballNodeCos (u v : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (2 ^ 102) (ballNodeDen u v))
      (Nat.mul (2 ^ 100) (Nat.mul 121 (Nat.mul v v))))
    (Nat.mul (2 ^ 100) (Nat.mul 256 (Nat.mul u u)))) (ballNodeDen u v)

/-- `2^102 + 2^100 sin 2β`, rounded down. -/
def ballNodeSin (u v : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul (2 ^ 102) (ballNodeDen u v))
    (Nat.mul (2 ^ 100) (Nat.mul 352 (Nat.mul u v)))) (ballNodeDen u v)

/-- The rows of the biased `2^102 + 2^100 cos 2mβ` and `2^102 + 2^100 sin 2mβ`, `m ≤ 300`, in slots
of width `104`. -/
def ballModeRows (u v : ℕ) : ℕ × ℕ :=
  rotationRowsStrict 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) 104 301

/-- The coefficient row `m` of the component `k`, all fields side by side, in slots of width
`135` biased by `2^134`. -/
def spreadTableRow (k : Fin 3) (m : ℕ) : ℕ :=
  Nat.add (spread 25 135 12 (slotWindow 25 2850 0 (intermediateTableRow k m)))
    (constSlots 135 2850 (2 ^ 134 - 2 ^ 24))

/-- `∑_{m ≤ 300} C_{j k m l} (2^100 cos 2mβ)` in slot `150 j + l`, for all fields and modes. -/
def ballFirstStage (k : Fin 3) (u v : ℕ) : ℕ :=
  packedRowCombination 135 2850 301 (2 ^ 102) (fun m ↦ slot 104 m (ballModeRows u v).1)
    (intermediateWideRow k)

/-- `2^79 cos² β / sin β = 2^79 · 121 v² / (16 u √D)`, rounded down by an integer square root. -/
def ballWeight (u v : ℕ) : ℕ :=
  Nat.sqrt (Nat.div (Nat.mul (Nat.mul (Nat.mul 121 (Nat.mul v v)) (Nat.mul 121 (Nat.mul v v)))
    (2 ^ 158)) (Nat.mul (Nat.mul 256 (Nat.mul u u)) (ballNodeDen u v)))

/-- The coefficients of `Θ_{k,l}` of the frame component `k` of all intermediate fields over
`(4π)^(-1/2)` at the node `r = 32 u / v`, on the grid `2^-47`, in slots of width `264` offset by the
weight: slot `150 j + l` is `round (c W / 2^162) + W` for the first-stage value `c` and the weight
`W = ballWeight u v` (the offset `2^162` of the slots before the product makes the offset after it
the integer `W`). -/
def ballPRows (k : Fin 3) (u v : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.mul (Nat.add (spread 135 264 12
      (slotWindow 135 2850 0 (ballFirstStage k u v)))
      (constSlots 264 2850 (2 ^ 162 - 2 ^ 134))) (ballWeight u v)) (constSlots 264 2850 (2 ^ 161)))
    162) (constSlots 264 2850 (2 ^ 102 - 1))

/-! ### The packed operations -/

/-- Every stored intermediate row fits 2850 slots of width 135, covering 19 fields with 150 angular
coefficients each. -/
theorem intermediateWideRow_lt (k : Fin 3) {m : ℕ} (hm : m < 301) :
    intermediateWideRow k m < 2 ^ (135 * 2850) := by
  have h : ∀ t : Binary64WordTree 301, (∀ i : Fin 301, t.get i < 2 ^ (135 * 2850)) →
      t.getNat m < 2 ^ (135 * 2850) := fun t ht ↦ by
    rw [show m = (⟨m, hm⟩ : Fin 301).val from rfl, Binary64WordTree.getNat_eq_get]
    exact ht _
  have hl : ∀ (d x : ℕ) (i : Fin 301),
      (Binary64WordTree.ofPackedSlots (135 * 2850) d 301 x).get i < 2 ^ (135 * 2850) :=
    fun d x i ↦ by rw [Binary64WordTree.get_ofPackedSlots]; exact slot_lt _ _ _
  unfold intermediateWideRow
  -- The branch is selected and the table unfolded by rewriting: leaving both to unification makes
  -- the kernel rebuild the table from its literal, which does not end when the bodies of Mathlib's
  -- definitions are visible.
  cases Nat.beq k.val 0
  · cases Nat.beq k.val 1
    · rw [Bool.cond_false, Bool.cond_false, intermediateWideRows2]
      exact h _ (hl _ _)
    · rw [Bool.cond_false, Bool.cond_true, intermediateWideRows1]
      exact h _ (hl _ _)
  · rw [Bool.cond_true, intermediateWideRows0]
    exact h _ (hl _ _)

end NavierStokes.Nonuniqueness.FiniteRank
