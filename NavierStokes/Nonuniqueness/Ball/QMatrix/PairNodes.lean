/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.AngularPiRows
public import NavierStokes.Nonuniqueness.Ball.QTables.GRows
public import CAS.Numerics.TrigFixedPoint

/-!
# The angular-radial weights of the compensation pairing at the nodes

For a block pair of angular factors `(k, l, i)`, `(k', l', j)` the angular integral of the
compensation pairing against angular mode `n` on the grid `2 ^ (-54)` is `angularModeFixed`: the
rational part `angularMomentRatFast` plus `π` (`piFixed 71`) times the `π` part
`angularMomentPiFast`, shifted by `20 + 2 (l + l')` bits and rounded. `angularModeRow` packs the
`150` values plus `2 ^ 63`, reversed, in `136`-bit slots; with the stored rows of radial
combinations `gNodeRowStored s p i` it gives the weights of the nodes in the pairing integrand
(`cNodeFast` in `QMatrix/Assembly`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Fluid.Stokes.Ball

/-- Every `f j`, `j < n`, holds, as a loop of `Nat.rec`. -/
def natAll (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun j acc ↦ acc && f j) n

/-- The recursive Boolean conjunction expresses exactly that every index below `n` satisfies its
predicate; the empty range is accepted. -/
theorem natAll_eq_true {n : ℕ} {f : ℕ → Bool} : natAll n f = true ↔ ∀ j < n, f j = true := by
  induction n with
  | zero => simp [natAll]
  | succ n ih =>
    change (natAll n f && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hn⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h j hj
      · exact hn
    · intro h
      exact ⟨fun j hj ↦ h j (by omega), h n (by omega)⟩

/-- The angular integral against angular mode `n` on the grid `2 ^ (-54)`. -/
def angularModeFixed (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    ℤ :=
  roundShift (20 + 2 * (l + l'))
    (angularMomentRatFast 72 500 150 k l k' l' i j n +
      piFixed 71 * angularMomentPiFast 500 k l k' l' i j n)

/-- The `150` angular values plus `2 ^ 63`, reversed, in `136`-bit slots. -/
def angularModeRow (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  packSlots 136 150 fun q ↦ (angularModeFixed k l k' l' i j (149 - q) + 2 ^ 63).toNat

/-- The weight sum of the collected angular terms from the factor sums. -/
def angularWeightFast (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  collectedAngularSum id (fun J J' u v _ _ ↦ weightFast J J' u v) k l k' l' i j

/-- The angular values fit `63` bits and the angular products fit their `500`-bit slots. -/
def angularModeCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : Bool :=
  Nat.blt (Nat.mul (angularWeightFast k l k' l' i j) (2 ^ 74)) (2 ^ 500) &&
    natAll 150 fun n ↦ Nat.blt (angularModeFixed k l k' l' i j n).natAbs (2 ^ 63)

end NavierStokes.Nonuniqueness.Ball
